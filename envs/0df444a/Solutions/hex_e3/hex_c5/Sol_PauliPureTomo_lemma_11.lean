-- Prove2me | solution 1 for PauliPureTomo.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T23:57:28.056816+00:00
-- url     : https://prove2.me/submissions/6b63ec67-f7a2-4b84-80ae-777436cec9de

import Mathlib
import Definitions.hex_6b.hex_d6.Def_PauliPureTomo_estimate
set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder Classical
open LindbladTolerant.Testing PauliPureTomo
noncomputable section
namespace Basis11

private def eff (c : Fin 3) (s i j : Bool) : ℂ :=
  ((if i = j then 1 else 0) + (sgn s : ℂ) * onePauli (basisLetter c) i j) / 2

private lemma expanded {n : ℕ} (B : PBasis n) (s i j : Qubits n) :
    basisEffect B s i j = ∏ q, eff (B q) (s q) (i q) (j q) := rfl

private lemma eff_sum (c : Fin 3) (i j : Bool) :
    (∑ s : Bool, eff c s i j) = if i = j then 1 else 0 := by
  simp only [Fintype.sum_bool, eff, sgn, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

private lemma third (s i j : Bool) (h : s ≠ i) : eff 2 s i j = 0 := by
  cases s <;> cases i <;> cases j <;> norm_num [eff, sgn, onePauli, Fin.ext_iff, basisLetter] at *

set_option maxHeartbeats 900000 in
private lemma square (c : Fin 3) (s i j : Bool) :
    (∑ z : Bool, conj (eff c s z i) * eff c s z j) = eff c s i j := by
  fin_cases c <;> cases s <;> cases i <;> cases j <;>
     norm_num [Fintype.sum_bool, eff, sgn, onePauli, Fin.ext_iff, basisLetter, Complex.ext_iff,
       Complex.div_re, Complex.div_im, Complex.normSq_apply]

private lemma complete {n : ℕ} (B : PBasis n) (i j : Qubits n) :
    (∑ s, basisEffect B s i j) = if i = j then 1 else 0 := by
  simp only [expanded]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun q s => eff (B q) s (i q) (j q))]
  simp only [eff_sum, Finset.prod_ite_zero, Finset.mem_univ, forall_const, Finset.prod_const_one,
    ← funext_iff]

private lemma factor {n : ℕ} (B : PBasis n) (s : Qubits n) :
    (basisEffect B s)ᴴ * basisEffect B s = basisEffect B s := by
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, expanded,
    map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun q z =>
    conj (eff (B q) (s q) z (i q)) * eff (B q) (s q) z (j q))]
  simp only [square]

lemma pos {n : ℕ} (ψ : Vec n) (B : PBasis n) (s : Qubits n) : 0 ≤ basisWeight ψ B s := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (basisEffect B s)
  rw [factor] at h
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ψ)).1

-- Transfer an event from the outcome to the row index of a nonzero effect.
private lemma event_sum {n : ℕ} (ψ : Vec n) (B : PBasis n)
    (A D : Qubits n → Prop) [DecidablePred A] [DecidablePred D]
    (h : ∀ s i j, basisEffect B s i j ≠ 0 → (A s ↔ D i)) :
    (∑ s, if A s then basisWeight ψ B s else 0) =
    ∑ i, if D i then Complex.normSq (ψ i) else 0 := by
  have sum_ij (i j : Qubits n) :
      (∑ s ∈ Finset.univ.filter A, basisEffect B s i j) =
      if D i then (if i = j then 1 else 0) else 0 := by
    rw [Finset.sum_filter, ← complete B i j, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : basisEffect B s i j = 0
    · simp [h0]
    · simp [h s i j h0]
  rw [← Finset.sum_filter]
  unfold basisWeight PauliPureTomo.inner Matrix.mulVec dotProduct
  rw [← Complex.re_sum, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_ij]
  by_cases hd : D i
  · simp [hd, mul_comm (conj (ψ i)), Complex.mul_conj]
  · simp [hd]

lemma mass {n : ℕ} (ψ : Vec n) (hψ : IsUnitVec ψ) (B : PBasis n) :
    ∑ s, basisWeight ψ B s = 1 := by
  have h := event_sum ψ B (fun _ => True) (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  simpa [show (∑ i, Complex.normSq (ψ i)) = 1 from hψ] using h

lemma «prefix» {n k : ℕ} (ψ : Vec n) (P : Pauli k) (x : Fin (n-k) → Bool) :
    (∑ s, if prefixBits k s = x then basisWeight ψ (pairBasis n ⟨k,P⟩) s else 0) =
    prefixWeight ψ x := by
  refine event_sum ψ _ (fun s => prefixBits k s = x) (HasPrefix x) ?_
  intro s i j hn
  have hs (l : Fin (n-k)) (hl : l.val < n) : s ⟨l.val,hl⟩ = i ⟨l.val,hl⟩ := by
    by_contra hc
    apply hn
    rw [expanded]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨l.val,hl⟩ : Fin n)) ?_
    have h2 : pairBasis n ⟨k,P⟩ ⟨l.val,hl⟩ = 2 := dif_pos l.isLt
    rw [h2]
    apply third _ _ _ hc
  constructor
  · intro h l hl
    exact (hs l hl).symm.trans (congrFun h l)
  · intro h
    funext l
    exact (hs l (by omega)).trans (h l (by omega))

end Basis11


namespace Grid11

private lemma count_card (M : List MPair) (a : MPair) :
    M.count a = (Finset.univ.filter (fun i => M.get i = a)).card := by
  calc
    _ = ((List.finRange M.length).map M.get).count a := by rw [List.map_get_finRange]
    _ = _ := by
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
        List.toFinset_filter, List.toFinset_finRange]
      simp only [Function.comp_apply, beq_iff_eq]

private lemma count_block {α : Type} (a : MPair) (l : List α) (b : α) (hb : b ∈ l)
    (f : α → List MPair) : (f b).count a ≤ (l.flatMap f).count a := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    rw [List.flatMap_cons, List.count_append]
    rcases List.mem_cons.mp hb with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private lemma repeats {k : ℕ} (P : Pauli k) (r : ℕ) (l : List (Pauli k)) :
    l.count P * r ≤ (l.flatMap fun A => List.replicate r (⟨k,A⟩ : MPair)).count ⟨k,P⟩ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    rw [List.count_cons, List.flatMap_cons, List.count_append, List.count_replicate]
    by_cases h : A = P
    · subst A
      simpa only [beq_self_eq_true, if_true, Nat.add_mul, one_mul, Nat.add_comm] using
        Nat.add_le_add_left ih r
    · rw [if_neg (by simpa using h), add_zero]
      exact ih.trans (Nat.le_add_left _ _)

lemma multiplicity {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ε C e : ℝ) (he : e ∈ epsGrid n ε)
    (Q : QueryFamily) (P : Pauli k) :
    (Q k e).count P * copiesPer C n ε e k ≤
      (Finset.univ.filter (fun i => (buildMeasurementSet Q C n ε).get i = (⟨k,P⟩ : MPair))).card := by
  rw [← count_card, buildMeasurementSet]
  cases k with
  | zero => omega
  | succ k =>
    refine le_trans ?_ (count_block _ _ k (List.mem_range.mpr hkn) _)
    refine le_trans ?_ (count_block _ _ e he _)
    exact repeats P _ _

private lemma filter_length {α β : Type} (p : α → Prop) [DecidablePred p]
    (f : α → β) (l : List α) :
    (l.filterMap fun i => if p i then some (f i) else none).length =
      (l.filter fun i => decide (p i)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p i <;> simp [h, ih]

lemma labeled_eq {n k : ℕ} (M : List MPair) (o : Fin M.length → Qubits n)
    (x : Fin (n-k) → Bool) (P : Pauli k) :
    (labeled M o k x P).length =
      (Finset.univ.filter (fun i => M.get i = (⟨k,P⟩ : MPair) ∧ prefixBits k (o i) = x)).card := by
  unfold labeled
  rw [filter_length, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq]

-- Choose the largest dyadic precision meeting the requested tolerance. The finite
-- grid reaches that tolerance because the prefix has mass at most one.
private lemma dyadic {n : ℕ} (ε D : ℝ) (hε : 0 < ε) (hD : 0 < D)
    (hD' : D ≤ 2 ^ n) (he : ε / D < 2) :
    ∃ e ∈ epsGrid n ε, e ≤ 0.01 * (ε / D) ∧ 1 / 200 ≤ D * (e / ε) := by
  have hc : 100 * (2 : ℝ) ^ n / ε ≤ (2 : ℝ) ^ epsIndexMax n ε := by
    rw [← Real.rpow_natCast 2 (epsIndexMax n ε),
      ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)]
    exact Nat.le_ceil _
  have hlast : ((1 : ℝ) / 2) ^ epsIndexMax n ε ≤ 0.01 * (ε / D) := by
    rw [one_div, inv_pow, inv_eq_one_div]
    rw [div_le_iff₀ hε] at hc
    field_simp
    linarith only [hc, hD']
  have hp : ∃ j : ℕ, ((1 : ℝ) / 2) ^ j ≤ 0.01 * (ε / D) := ⟨_, hlast⟩
  let j := Nat.find hp
  have hj : j ≤ epsIndexMax n ε := Nat.find_min' hp hlast
  refine ⟨((1 : ℝ) / 2) ^ j, List.mem_map.mpr ⟨j,
    List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hj)), rfl⟩, Nat.find_spec hp, ?_⟩
  have hhalf : 0.01 * (ε / D) ≤ 2 * ((1 : ℝ) / 2) ^ j := by
    cases hj0 : j with
    | zero =>
      rw [pow_zero]
      linarith only [he]
    | succ i =>
      have hprev := lt_of_not_ge (Nat.find_min hp (show i < j by omega))
      rw [pow_succ]
      linarith only [hprev]
  field_simp at hhalf ⊢
  linarith only [hhalf]

lemma grid {n k : ℕ} (hn : 1 ≤ n) (ε C : ℝ) (hε : 0 < ε) (hC : 10000 ≤ C)
    (ψ : Vec n) (hψ : IsUnitVec ψ) (x : Fin (n-k) → Bool) (hx : 0 < prefixWeight ψ x)
    (he : epsNode ε ψ x < 2) :
    ∃ e ∈ epsGrid n ε, e ≤ 0.01 * epsNode ε ψ x ∧
      32 * (n:ℝ) ≤ prefixWeight ψ x * (copiesPer C n ε e k : ℝ) := by
  have hmass : prefixWeight ψ x ≤ 1 := by
    unfold IsUnitVec at hψ
    unfold prefixWeight
    refine le_trans (Finset.sum_le_sum ?_) hψ.le
    intro i _
    split
    · exact le_rfl
    · exact Complex.normSq_nonneg _
  have hd : 2 ^ (n-k) * prefixWeight ψ x ≤ (2 : ℝ) ^ n := by
    refine le_trans (mul_le_of_le_one_right (by positivity) hmass) ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)
  obtain ⟨e, hem, hee, hlo⟩ := dyadic ε _ hε (by positivity) hd he
  refine ⟨e, hem, hee, ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hraw : 50 * (n : ℝ) ^ 2 ≤
      prefixWeight ψ x * (C * (e / ε) * 2 ^ (n-k) * (n : ℝ) ^ 2) := by
    calc
      50 * (n : ℝ) ^ 2 = 10000 * (1 / 200) * (n : ℝ) ^ 2 := by ring
      _ ≤ C * (2 ^ (n-k) * prefixWeight ψ x * (e / ε)) * (n : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC hlo (by norm_num)
          (by linarith only [hC])) (sq_nonneg _)
      _ = _ := by ring
  have hfloor := mul_lt_mul_of_pos_left
    (Nat.lt_floor_add_one (C * (e / ε) * 2 ^ (n-k) * (n : ℝ) ^ 2)) hx
  unfold copiesPer
  nlinarith only [hfloor, hraw, hmass, hn', sq_nonneg ((n : ℝ) - 1)]

end Grid11


namespace Tail11

open scoped Classical

lemma tail {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι] (w : ι → Ω → ℝ)
    (hw : ∀ i s, 0 ≤ w i s) (hm : ∀ i, ∑ s, w i s = 1)
    (E : ι → Ω → Prop) [∀ i s, Decidable (E i s)] (p : ι → ℝ)
    (hp : ∀ i, (∑ s, if E i s then w i s else 0) = p i)
    (n t : ℕ) (ht : 1 ≤ t) (hμ : 32 * (n : ℝ) * t ≤ ∑ i, p i) (hn : 1 ≤ n) :
    (∑ o : ι → Ω, (∏ i, w i (o i)) *
      (if (Finset.univ.filter (fun i => E i (o i))).card < t then (1 : ℝ) else 0)) ≤
      Real.exp (-8 * (n : ℝ)) := by
  let f := fun i s => w i s * Real.exp (-(if E i s then (1 : ℝ) else 0))
  have hf (i : ι) : (∑ s, f i s) ≤ Real.exp (-(p i / 2)) := by
    calc
      _ ≤ ∑ s, (w i s - (if E i s then w i s else 0) / 2) := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : E i s
        · simp only [f, if_pos hs]
          linarith only [mul_le_mul_of_nonneg_left Real.exp_neg_one_lt_half.le (hw i s)]
        · simp [f, hs]
      _ = 1 - p i / 2 := by
        rw [Finset.sum_sub_distrib, hm, ← Finset.sum_div, hp]
      _ ≤ _ := by
        rw [sub_eq_add_neg, add_comm]
        exact Real.add_one_le_exp _
  calc
    _ ≤ ∑ o : ι → Ω, (∏ i, f i (o i)) * Real.exp t := by
      apply Finset.sum_le_sum
      intro o _
      dsimp only [f]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
        Finset.sum_boole, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hw i (o i))
      split
      · rename_i h
        rw [add_comm, ← sub_eq_add_neg]
        exact Real.one_le_exp (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
      · exact (Real.exp_pos _).le
    _ = (∏ i, ∑ s, f i s) * Real.exp t := by
      rw [← Finset.sum_mul, Fintype.prod_sum (κ := fun _ => Ω) f]
    _ ≤ (∏ i, Real.exp (-(p i / 2))) * Real.exp t := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Finset.prod_le_prod
        (fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (hw i s) (Real.exp_pos _).le)
        (fun i _ => hf i)
    _ ≤ _ := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Real.exp_add,
        Real.exp_le_exp]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith only [hμ, mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg t : (0 : ℝ) ≤ t),
        mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        Nat.cast_nonneg n (α := ℝ)]

end Tail11

namespace Readiness11

lemma one_failure {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (ψ : Vec n) (hψ : IsUnitVec ψ) (x : Fin (n-k) → Bool) (hx : 0 < prefixWeight ψ x)
    (ε C e : ℝ) (he : e ∈ epsGrid n ε) (hc : 32 * (n:ℝ) ≤ prefixWeight ψ x *
      (copiesPer C n ε e k : ℝ)) (Q : QueryFamily) (P : Pauli k) :
    let M := buildMeasurementSet Q C n ε
    recordProb ψ M (fun o => (labeled M o k x P).length < (Q k e).count P) ≤
      Real.exp (-8 * (n:ℝ)) := by
  intro M
  let t := (Q k e).count P
  by_cases ht : 1 ≤ t
  · let w (i : Fin M.length) (s : Qubits n) := basisWeight ψ (pairBasis n (M.get i)) s
    let E (i : Fin M.length) (s : Qubits n) := M.get i = (⟨k,P⟩ : MPair) ∧ prefixBits k s = x
    let p (i : Fin M.length) := if M.get i = (⟨k,P⟩ : MPair) then prefixWeight ψ x else 0
    have hp (i : Fin M.length) : (∑ s, if E i s then w i s else 0) = p i := by
      by_cases hi : M.get i = (⟨k,P⟩ : MPair)
      · simpa only [E,p,w,hi,true_and,if_true] using Basis11.prefix ψ P x
      · simp only [E,p,hi,false_and,if_false,Finset.sum_const_zero]
    have hμ : 32 * (n:ℝ) * t ≤ ∑ i, p i := by
      unfold p
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hm : (t:ℝ) * (copiesPer C n ε e k : ℝ) ≤
          ((Finset.univ.filter (fun i => M.get i = (⟨k,P⟩ : MPair))).card : ℝ) := by
        exact_mod_cast Grid11.multiplicity hk hkn ε C e he Q P
      calc
        _ ≤ prefixWeight ψ x * (copiesPer C n ε e k : ℝ) * t :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (t:ℝ) * (copiesPer C n ε e k : ℝ) * prefixWeight ψ x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm hx.le
    have h := Tail11.tail w (fun _ _ => Basis11.pos ..) (fun _ => Basis11.mass ψ hψ _)
      E p hp n t ht hμ hn
    simp only [recordProb, Grid11.labeled_eq, recordWeight]
    exact h
  · have heq : (Q k e).count P = 0 := Nat.eq_zero_of_not_pos ht
    simp [recordProb, heq, (Real.exp_pos _).le]

lemma union {n k : ℕ} (ψ : Vec n) (hψ : IsUnitVec ψ) (M : List MPair)
    (G : (Fin M.length → Qubits n) → Prop)
    (F : Pauli k → (Fin M.length → Qubits n) → Prop)
    (cover : ∀ o, ¬ G o → ∃ P, F P o)
    (bound : ∀ P, recordProb ψ M (F P) ≤ Real.exp (-8 * (n:ℝ))) :
    1 - (4:ℝ)^k * Real.exp (-8 * (n:ℝ)) ≤ recordProb ψ M G := by
  have hmass : (∑ o, recordWeight ψ M o) = 1 := by
    unfold recordWeight
    rw [← Fintype.prod_sum]
    simp only [Basis11.mass ψ hψ, Finset.prod_const_one]
  have h : 1 ≤ recordProb ψ M G + ∑ P, recordProb ψ M (F P) := by
    unfold recordProb
    refine le_trans hmass.symm.le ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro o _
    have hpos : 0 ≤ recordWeight ψ M o := Finset.prod_nonneg fun _ _ => Basis11.pos ..
    have hn (P : Pauli k) (_ : P ∈ (Finset.univ : Finset (Pauli k))) :
        0 ≤ recordWeight ψ M o * (if F P o then (1:ℝ) else 0) :=
      mul_nonneg hpos (by split <;> norm_num)
    by_cases hg : G o
    · rw [if_pos hg, mul_one]
      exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
    · rw [if_neg hg, mul_zero, zero_add]
      obtain ⟨P,hP⟩ := cover o hg
      simpa only [if_pos hP,mul_one] using Finset.single_le_sum hn (Finset.mem_univ P)
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun P _ => bound P)
  simp only [Finset.sum_const, Finset.card_univ, Pauli, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  linarith

lemma rate {n k : ℕ} (hk : k ≤ n) :
    (4:ℝ)^k * Real.exp (-8 * (n:ℝ)) ≤ (2:ℝ)^(-((1:ℝ)*n)) := by
  have hn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4), ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) k), mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)]

end Readiness11

theorem solution :
    ∃ C₀ c : ℝ, 0 < c ∧ ∀ C : ℝ, C₀ ≤ C → ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ ψ : Vec n, IsUnitVec ψ → ∀ Q : QueryFamily,
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ x : Fin (n - k) → Bool,
          0 < prefixWeight ψ x → epsNode ε ψ x < 2 →
            1 - (2 : ℝ) ^ (-(c * n)) ≤ recordProb ψ (buildMeasurementSet Q C n ε) (fun o =>
              ∃ ε' ∈ epsGrid n ε, ε' ≤ 0.01 * epsNode ε ψ x ∧
                Ready (buildMeasurementSet Q C n ε) o Q k x ε') := by
  refine ⟨10000,1,by norm_num,?_⟩
  intro C hC n hn ε hε _ ψ hψ Q k hk hkn x hx he
  obtain ⟨e,he',he'',hc⟩ := Grid11.grid (k:=k) hn ε C hε hC ψ hψ x hx he
  apply le_trans (sub_le_sub_left (Readiness11.rate hkn) _)
  apply Readiness11.union ψ hψ _ _ _ _ (Readiness11.one_failure hn hk hkn ψ hψ x hx ε C e he' hc Q)
  intro o hg
  by_contra! hall
  exact hg ⟨e,he',he'',fun P _ => hall P⟩
