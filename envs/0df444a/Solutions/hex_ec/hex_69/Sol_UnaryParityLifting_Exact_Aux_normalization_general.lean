-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.normalization_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:43.972315+00:00
-- url     : https://prove2.me/submissions/b7d39947-4fdf-46dc-a06c-9db4680373c6

import Mathlib
import Definitions.hex_ab.hex_44.Def_UnaryParityLifting_Exact_certificateSyntax

namespace NRMNorm
set_option linter.unusedSectionVars false
open UnaryParityLifting.Exact

section
variable {V : Type*} [Fintype V] [DecidableEq V]

def eqn (p : V × Bool) : ParityEquation V := ⟨Pi.single p.1 1, fieldBit p.2⟩

noncomputable def lit (p : V × Bool) (x : V → Bool) : ℝ := if x p.1 = p.2 then 0 else 1

lemma eqn_fails (p : V × Bool) (x : V → Bool) :
    (∑ v, (eqn p).coefficients v * fieldBit (x v)) ≠ (eqn p).rhs ↔ x p.1 ≠ p.2 := by
  have : (∑ v, (eqn p).coefficients v * fieldBit (x v)) = fieldBit (x p.1) := by
    simp [eqn, Pi.single_apply]
  rw [this]
  simp only [eqn]
  cases h1 : x p.1 <;> cases h2 : p.2 <;> simp [fieldBit]

open Classical in
lemma list_prod_lit (ls : List (V × Bool)) (x : V → Bool) :
    (ls.map (fun p => lit p x)).prod = if ∀ p ∈ ls, x p.1 ≠ p.2 then (1 : ℝ) else 0 := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : x a.1 = a.2 <;> simp [lit, ha]

lemma parityIndicator_map (ls : List (V × Bool)) (x : V → Bool) :
    parityIndicator (ls.map eqn) x = (ls.map (fun p => lit p x)).prod := by
  classical
  rw [list_prod_lit]
  unfold parityIndicator
  congr 1
  apply propext
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr (fun p _ => eqn_fails p x)

lemma clauseIndicator_eq (C : LiftSAParity.Clause V) (x : V → Bool) :
    clauseIndicator C x = (C.toList.map (fun p => lit p x)).prod := by
  classical
  rw [list_prod_lit]
  unfold clauseIndicator LiftSAParity.Falsifies
  congr 1
  apply propext
  simp

lemma lit_true (v : V) (x : V → Bool) : lit (v, true) x = 1 - realBit (x v) := by
  cases h : x v <;> simp [lit, realBit, h]

lemma lit_false (v : V) (x : V → Bool) : lit (v, false) x = realBit (x v) := by
  cases h : x v <;> simp [lit, realBit, h]

def tele : List V → List (V × List V)
  | [] => []
  | a :: l => (a, []) :: (tele l).map (fun zo => (zo.1, a :: zo.2))

lemma tele_length (l : List V) : (tele l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tele, ih]

lemma tele_sum (r : V → ℝ) (l : List V) :
    1 - (l.map r).prod = ((tele l).map (fun zo => (1 - r zo.1) * (zo.2.map r).prod)).sum := by
  induction l with
  | nil => simp [tele]
  | cons a l ih =>
    simp only [tele, List.map_cons, List.prod_cons, List.sum_cons, List.map_map, List.map_nil,
      List.prod_nil, mul_one]
    have : ((tele l).map ((fun zo : V × List V => (1 - r zo.1) * (zo.2.map r).prod) ∘
        (fun zo => (zo.1, a :: zo.2)))) =
        (tele l).map (fun zo => r a * ((1 - r zo.1) * (zo.2.map r).prod)) := by
      apply List.map_congr_left
      intro zo _
      simp only [Function.comp, List.map_cons, List.prod_cons]
      ring
    rw [this, List.sum_map_mul_left, ← ih]
    ring

noncomputable def posSummands (Cl : List (V × Bool)) (l : List V) (w : ℕ) (hw : 0 < w) :
    List (ParitySummand V) :=
  (tele l).map (fun zo =>
    ⟨(Cl ++ (zo.1, true) :: zo.2.map (fun o => (o, false))).map eqn, w, hw⟩)

noncomputable def negSummand (Cl : List (V × Bool)) (l : List V) (w : ℕ) (hw : 0 < w) :
    ParitySummand V :=
  ⟨(Cl ++ l.map (fun o => (o, false))).map eqn, w, hw⟩

lemma map_lit_false (l : List V) (x : V → Bool) :
    (l.map (fun o => (o, false))).map (fun p => lit p x) = l.map (fun v => realBit (x v)) := by
  rw [List.map_map]; apply List.map_congr_left; intro o _; simp [lit_false]

lemma posSummands_val (Cl : List (V × Bool)) (l : List V) (w : ℕ) (hw : 0 < w) (x : V → Bool) :
    ((posSummands Cl l w hw).map (fun t => (t.weight : ℝ) * parityIndicator t.clause x)).sum =
      (w : ℝ) * (Cl.map (fun p => lit p x)).prod *
        (1 - (l.map (fun v => realBit (x v))).prod) := by
  rw [tele_sum, ← List.sum_map_mul_left, posSummands, List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro zo _
  simp only [Function.comp]
  rw [parityIndicator_map]
  simp only [List.map_append, List.map_cons, map_lit_false, List.prod_append, List.prod_cons,
    lit_true]
  ring

lemma negSummand_val (Cl : List (V × Bool)) (l : List V) (w : ℕ) (hw : 0 < w) (x : V → Bool) :
    ((negSummand Cl l w hw).weight : ℝ) * parityIndicator (negSummand Cl l w hw).clause x =
      (w : ℝ) * (Cl.map (fun p => lit p x)).prod * (l.map (fun v => realBit (x v))).prod := by
  simp only [negSummand]
  rw [parityIndicator_map]
  simp only [List.map_append, map_lit_false, List.prod_append]
  ring

noncomputable def extra (p : MvPolynomial V ℤ) (C : LiftSAParity.Clause V) (d : V →₀ ℕ) :
    List (ParitySummand V) :=
  if hk : 0 < p.coeff d then posSummands C.toList d.support.toList (p.coeff d).toNat (by omega)
  else if hk' : p.coeff d < 0 then
    [negSummand C.toList d.support.toList (p.coeff d).natAbs (by omega)]
  else []

lemma extra_val (p : MvPolynomial V ℤ) (C : LiftSAParity.Clause V) (d : V →₀ ℕ) (x : V → Bool) :
    ((extra p C d).map (fun t => (t.weight : ℝ) * parityIndicator t.clause x)).sum =
      ((p.coeff d).toNat : ℝ) * clauseIndicator C x *
          (1 - (d.support.toList.map (fun v => realBit (x v))).prod) +
        ((-p.coeff d).toNat : ℝ) * clauseIndicator C x *
          (d.support.toList.map (fun v => realBit (x v))).prod := by
  rw [clauseIndicator_eq]
  unfold extra
  split_ifs with hk hk'
  · rw [posSummands_val]
    have : (-p.coeff d).toNat = 0 := by omega
    simp [this]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [negSummand_val]
    have h1 : (p.coeff d).toNat = 0 := by omega
    have h2 : (p.coeff d).natAbs = (-p.coeff d).toNat := by omega
    simp [h1, h2]
  · have h1 : (p.coeff d).toNat = 0 := by omega
    have h2 : (-p.coeff d).toNat = 0 := by omega
    simp [h1, h2]

lemma extra_weight (p : MvPolynomial V ℤ) (C : LiftSAParity.Clause V) (d : V →₀ ℕ) :
    (p.coeff d).toNat + ((extra p C d).map (fun t => t.weight)).sum ≤
      (Fintype.card V + 1) * (p.coeff d).natAbs := by
  unfold extra
  have hc : d.support.card ≤ Fintype.card V := Finset.card_le_univ _
  split_ifs with hk hk'
  · simp only [posSummands, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
      List.length_map, tele_length, Finset.length_toList, smul_eq_mul]
    have : (p.coeff d).toNat = (p.coeff d).natAbs := by omega
    rw [this]
    nlinarith
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, negSummand]
    have : (p.coeff d).toNat = 0 := by omega
    rw [this, zero_add]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · have : (p.coeff d).toNat = 0 := by omega
    simp [this]

lemma sum_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma pow_realBit (b : Bool) (n : ℕ) (hn : n ≠ 0) : realBit b ^ n = realBit b := by
  cases b <;> simp [realBit, hn]

lemma eval_eq (p : MvPolynomial V ℤ) (x : V → Bool) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun v => realBit (x v)) p =
      ∑ d ∈ p.support, (((p.coeff d : ℤ)) : ℝ) * (d.support.toList.map (fun v => realBit (x v))).prod := by
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_map_toList]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact pow_realBit _ _ (Finsupp.mem_support_iff.mp hv)

lemma size_parts {H : LiftSAParity.CNF V} (enc : EncodingCharge V) (c : CertificateSyntax H) :
    ∑ C, integerMonomialMass (c.multipliers C) ≤ chargedSize enc c ∧
    (c.nonnegativePart.map (fun t => t.weight)).sum ≤ chargedSize enc c ∧
    (Finset.univ.filter (fun C => c.multipliers C ≠ 0)).card ≤ chargedSize enc c := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold chargedSize
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact Finset.sum_le_sum (fun C _ => by omega)
  · unfold chargedSize
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact List.sum_le_sum (fun t _ => by omega)
  · unfold chargedSize
    refine le_trans ?_ (Nat.le_add_right _ _)
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro C _
    by_cases h : c.multipliers C = 0
    · simp [h]
    · have := enc.ordinaryClause_pos C.val
      simp only [h, if_false, ne_eq, not_false_eq_true, if_true]
      omega

theorem main (S : ℕ)
    (H : LiftSAParity.CNF V) (enc : EncodingCharge V)
    (hcert : HasParityCertificate H enc S) :
    ∃ q : NormalizedCertificate H,
      q.Valid ∧ q.axiomMass ≤ S ∧ q.mass ≤ (Fintype.card V + 2) * S ∧
      q.axiomSupport ≤ S := by
  classical
  obtain ⟨c, hval, hsz⟩ := hcert
  obtain ⟨hM0, hW0, hX0⟩ := size_parts enc c
  have hM := le_trans hM0 hsz
  have hW := le_trans hW0 hsz
  have hX := le_trans hX0 hsz
  let p := c.multipliers
  let a : {C // C ∈ H} → ℕ := fun C => ∑ d ∈ (p C).support, ((p C).coeff d).toNat
  let extras : List (ParitySummand V) := (Finset.univ : Finset {C // C ∈ H}).toList.flatMap
    (fun C => (p C).support.toList.flatMap (fun d => extra (p C) C.val d))
  let q : NormalizedCertificate H := ⟨a, c.nonnegativePart ++ extras⟩
  have ha_le : ∀ C, a C ≤ integerMonomialMass (p C) := fun C =>
    Finset.sum_le_sum (fun d _ => by omega)
  -- weights of extras
  have hE : (extras.map (fun t => t.weight)).sum =
      ∑ C : {C // C ∈ H}, ∑ d ∈ (p C).support, ((extra (p C) C.val d).map (fun t => t.weight)).sum := by
    simp only [extras, sum_flatMap, Finset.sum_map_toList]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · -- validity
    intro x
    have hv := hval x
    simp only [q, List.map_append, List.sum_append]
    have hEx : (extras.map (fun t => (t.weight : ℝ) * parityIndicator t.clause x)).sum =
        ∑ C : {C // C ∈ H}, ((a C : ℝ) * clauseIndicator C.val x -
          MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun v => realBit (x v)) (p C) *
            clauseIndicator C.val x) := by
      simp only [extras, sum_flatMap, Finset.sum_map_toList, extra_val]
      apply Finset.sum_congr rfl
      intro C _
      rw [eval_eq, Finset.sum_mul]
      simp only [a, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      have hk : (((p C).coeff d : ℤ) : ℝ) = (((p C).coeff d).toNat : ℝ) - ((-(p C).coeff d).toNat : ℝ) := by
        have : (p C).coeff d = (((p C).coeff d).toNat : ℤ) - ((-(p C).coeff d).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hk]
      ring
    rw [hEx, Finset.sum_sub_distrib]
    rw [hv]
    ring
  · -- axiom mass
    exact le_trans (Finset.sum_le_sum (fun C _ => ha_le C)) hM
  · -- total mass
    show (∑ C, a C) + ((c.nonnegativePart ++ extras).map (fun t => t.weight)).sum ≤ _
    rw [List.map_append, List.sum_append, hE]
    have h1 : (∑ C, a C) + ∑ C : {C // C ∈ H}, ∑ d ∈ (p C).support,
        ((extra (p C) C.val d).map (fun t => t.weight)).sum ≤
        (Fintype.card V + 1) * ∑ C, integerMonomialMass (p C) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro C _
      simp only [a, integerMonomialMass, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum (fun d _ => extra_weight _ _ _)
    have h2 := Nat.mul_le_mul_left (Fintype.card V + 1) hM
    nlinarith
  · -- support
    show (Finset.univ.filter (fun C => a C ≠ 0)).card ≤ S
    refine le_trans (Finset.card_le_card ?_) hX
    intro C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro haC h0
    apply haC
    simp [a, p, h0]

end
end NRMNorm

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (S : ℕ)
    (H : LiftSAParity.CNF V) (hH : UnaryParityLifting.Exact.SourceCNF H)
    (enc : UnaryParityLifting.Exact.EncodingCharge V)
    (hcert : UnaryParityLifting.Exact.HasParityCertificate H enc S) :
    ∃ q : UnaryParityLifting.Exact.NormalizedCertificate H,
      q.Valid ∧ q.axiomMass ≤ S ∧ q.mass ≤ (Fintype.card V + 2) * S ∧
      q.axiomSupport ≤ S :=
  NRMNorm.main S H enc hcert
