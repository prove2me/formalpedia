-- Prove2me | solution 1 for IncidenceWidthOneIPS.exact_minimum_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T19:46:56.102966+00:00
-- url     : https://prove2.me/submissions/ad5d1450-0ee2-4ba6-9806-da6b3056c2ed

import Definitions.hex_85.hex_63.Def_T69P06LongClause
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 500000

namespace IncidenceWidthOneIPS

/-- Evaluating the recursive product circuit gives the corresponding product. -/
theorem unitProductCircuit_eval {n : ℕ} (is : List (Fin n)) :
    (unitProductCircuit is).eval =
      (is.map fun i => (1 + MvPolynomial.X (.unitClause i) : Poly n)).prod := by
  induction is with
  | nil => simp [unitProductCircuit, Circuit.eval]
  | cons i is ih => simp [unitProductCircuit, Circuit.eval, ih]

/-- The explicit circuit computes the canonical polynomial. -/
theorem canonicalCircuit_eval (n : ℕ) :
    (canonicalCircuit (n := n)).eval = canonicalCertificate (n := n) := by
  simp only [canonicalCircuit, Circuit.eval, unitProductCircuit_eval, canonicalCertificate,
    map_one]
  rw [← Fin.prod_univ_def]
  ac_rfl

/-- The unit-product circuit has four nodes per input and one leaf. -/
theorem unitProductCircuit_size {n : ℕ} (is : List (Fin n)) :
    (unitProductCircuit is).size = 4 * is.length + 1 := by
  induction is with
  | nil => simp [unitProductCircuit, Circuit.size]
  | cons i is ih => simp [unitProductCircuit, Circuit.size, ih]; omega

/-- The displayed formula has linear size, with the stated constant. -/
theorem canonicalCircuit_size (n : ℕ) : HasLinearSizeCanonicalWitness n := by
  unfold HasLinearSizeCanonicalWitness canonicalCircuit
  simp [Circuit.size, unitProductCircuit_size]
  omega

/-- The explicit certificate has total degree at most the number of units. -/
theorem canonicalCertificate_degree (n : ℕ) (hn : 0 < n) :
    (canonicalCertificate (n := n)).totalDegree ≤ n := by
  classical
  have hfactor (i : Fin n) :
      (1 + MvPolynomial.X (Var.unitClause i) : Poly n).totalDegree ≤ 1 := by
    calc
      (1 + MvPolynomial.X (Var.unitClause i) : Poly n).totalDegree ≤
          max (1 : Poly n).totalDegree (MvPolynomial.X (Var.unitClause i)).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ = 1 := by simp
  have hlist (is : List (Fin n)) :
      ((is.map fun i => (1 + MvPolynomial.X (Var.unitClause i) : Poly n)).prod).totalDegree ≤
        is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        calc
          ((1 + MvPolynomial.X (Var.unitClause i) : Poly n) *
              (is.map fun j => (1 + MvPolynomial.X (Var.unitClause j) : Poly n)).prod).totalDegree ≤
              (1 + MvPolynomial.X (Var.unitClause i) : Poly n).totalDegree +
                ((is.map fun j => (1 + MvPolynomial.X (Var.unitClause j) : Poly n)).prod).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ is.length + 1 := by
            exact (Nat.add_le_add (hfactor i) ih).trans (by omega)
  have hprod :
      (∏ i : Fin n, (1 + MvPolynomial.X (Var.unitClause i) : Poly n)).totalDegree ≤ n := by
    rw [Fin.prod_univ_def]
    simpa using hlist (List.finRange n)
  rw [canonicalCertificate]
  calc
    (MvPolynomial.X Var.longClause + 1 +
      ∏ i : Fin n, (1 + MvPolynomial.X (Var.unitClause i) : Poly n)).totalDegree ≤
        max (MvPolynomial.X Var.longClause + 1).totalDegree
          (∏ i : Fin n, (1 + MvPolynomial.X (Var.unitClause i) : Poly n)).totalDegree :=
      MvPolynomial.totalDegree_add _ _
    _ ≤ max 1 n := max_le_max
      (by
        calc
          (MvPolynomial.X Var.longClause + 1).totalDegree ≤
              max (MvPolynomial.X Var.longClause).totalDegree (1 : Poly n).totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ = 1 := by simp [MvPolynomial.totalDegree_X])
      hprod
    _ = n := by omega

/-- The explicit certificate is a formal IPS refutation. -/
theorem canonicalCertificate_refutation (n : ℕ) :
    IsRefutation (n := n) (canonicalCertificate (n := n)) := by
  classical
  constructor
  · simp [IsRefutation, canonicalCertificate, zeroPlaceholderSubstitution,
      inputSubstitution, inputX, longClauseIndicator]
    exact ZModModule.add_self 1
  · simp [IsRefutation, canonicalCertificate, zeroPlaceholderSubstitution,
      inputSubstitution, inputX, longClauseIndicator]
    let P : Poly n := ∏ i : Fin n, (1 + MvPolynomial.X (.input i))
    change P + 1 + P = 1
    calc
      P + 1 + P = 1 + (P + P) := by ac_rfl
      _ = 1 := by rw [ZModModule.add_self]; simp

/-- All upper-bound and canonical-witness properties hold. -/
theorem canonicalWitnessProperties (n : ℕ) (hn : 0 < n) :
    CanonicalWitnessProperties n := by
  exact ⟨canonicalCircuit_eval n, canonicalCertificate_refutation n,
    canonicalCertificate_degree n hn, canonicalCircuit_size n⟩

/-- Values of the zero-placeholder substitution at a Boolean point. -/
def zeroPlaceholderPoint {n : ℕ} (x : Fin n → F2) : Var n → F2
  | .input i => x i
  | .longClause => 0
  | .unitClause _ => 0
  | .booleanAxiom _ => 0

/-- The specialization substitutes each unit placeholder by its input. -/
def zeroPoint {n : ℕ} (x : Fin n → F2) : Var n → F2
  | .input i => x i
  | .longClause => 0
  | .unitClause i => x i
  | .booleanAxiom _ => 0

/-- Evaluation commutes with the zero-placeholder substitution. -/
theorem eval_zeroPlaceholder {n : ℕ} (x : Fin n → F2) (C : Poly n) :
    MvPolynomial.eval (zeroPlaceholderPoint x) (MvPolynomial.eval₂ MvPolynomial.C
      (zeroPlaceholderSubstitution (n := n)) C) =
      MvPolynomial.eval₂ (RingHom.id F2) (zeroPlaceholderPoint x) C := by
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval (zeroPlaceholderPoint x)).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval (zeroPlaceholderPoint x)) ∘ zeroPlaceholderSubstitution =
        zeroPlaceholderPoint x := by
    funext v
    cases v <;> simp [zeroPlaceholderPoint, zeroPlaceholderSubstitution, inputX]
  rw [hcoeff, hvars]

/-- Evaluation commutes with substitution by the input polynomials. -/
theorem eval_inputSubstitution {n : ℕ} (x : Var n → F2) (C : Poly n) :
    MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C
      (inputSubstitution (n := n)) C) =
      MvPolynomial.eval₂ (RingHom.id F2)
        (fun v => MvPolynomial.eval x (inputSubstitution v)) C := by
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  rw [hcoeff]
  rfl

/-- Every Boolean element satisfies its Boolean axiom. -/
theorem boolAxiom_eval (a : F2) : a ^ 2 + a = 0 := by
  fin_cases a <;> decide

/-- A refutation's specialized polynomial agrees pointwise with OR. -/
theorem refutation_pointwise_or {n : ℕ} (C : Poly n)
    (hC : IsRefutation C) (x : Fin n → F2) :
    MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) C =
      if ∀ i, x i = 0 then 0 else 1 := by
  classical
  by_cases hzero : ∀ i, x i = 0
  · have hz := congrArg (MvPolynomial.eval (zeroPlaceholderPoint x)) hC.1
    rw [eval_zeroPlaceholder] at hz
    have hpoints : zeroPlaceholderPoint x = zeroPoint x := by
      funext v
      cases v <;> simp [zeroPlaceholderPoint, zeroPoint, hzero]
    rw [hpoints] at hz
    simpa [hzero] using hz
  · have hnonzero : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hzero h
    obtain ⟨i, hi⟩ := hnonzero
    have hxi : x i = 1 := by
      have hv := ZMod.val_lt (x i)
      have hvne : (x i).val ≠ 0 := by
        intro hvzero
        apply hi
        exact (ZMod.val_eq_zero (x i)).mp hvzero
      have hval : (x i).val = 1 := by omega
      apply ZMod.val_injective 2
      rw [ZMod.val_one_eq_one_mod, Nat.one_mod]
      exact hval
    have hfactor : 1 + x i = 0 := by
      rw [hxi]
      exact ZModModule.add_self 1
    have hlong : ∏ i : Fin n, (1 + x i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hfactor
    have hassign :
        (MvPolynomial.eval (zeroPoint x)) ∘ inputSubstitution =
          zeroPoint x := by
      funext v
      cases v with
      | input j => simp [zeroPoint, inputSubstitution, inputX]
      | longClause =>
          simp [zeroPoint, inputSubstitution, longClauseIndicator, inputX, hlong]
      | unitClause j => simp [zeroPoint, inputSubstitution, inputX]
      | booleanAxiom j =>
          simp [zeroPoint, inputSubstitution, booleanAxiom, inputX, boolAxiom_eval]
    have hi_eval := congrArg (MvPolynomial.eval (zeroPoint x)) hC.2
    rw [eval_inputSubstitution] at hi_eval
    change MvPolynomial.eval₂ (RingHom.id F2)
      ((MvPolynomial.eval (zeroPoint x)) ∘ inputSubstitution) C =
        (MvPolynomial.eval (zeroPoint x)) 1 at hi_eval
    rw [hassign] at hi_eval
    simpa [hzero] using hi_eval

/-- The OR function has an odd number of satisfying Boolean inputs. -/
theorem sum_or_indicator {n : ℕ} (hn : 0 < n) :
    (∑ x : Fin n → F2, if ∀ i, x i = 0 then (0 : F2) else 1) = 1 := by
  classical
  have hzero (x : Fin n → F2) : (∀ i, x i = 0) ↔ x = 0 := by
    constructor
    · intro hx
      funext i
      exact hx i
    · intro hx i
      rw [hx]
      simp
  have hcardNat :
      (Finset.univ.filter fun x : Fin n → F2 => x ≠ 0).card =
        ∑ x : Fin n → F2, if x ≠ 0 then 1 else 0 := by
    simpa using (Finset.card_filter (fun x : Fin n → F2 => x ≠ 0) Finset.univ)
  have hcard :
      (∑ x : Fin n → F2, if x ≠ 0 then (1 : F2) else 0) =
        ((Finset.univ.filter fun x : Fin n → F2 => x ≠ 0).card : F2) := by
    rw [hcardNat, Nat.cast_sum]
    simp
  have hcount :
      (Finset.univ.filter fun x : Fin n → F2 => x ≠ 0).card = 2 ^ n - 1 := by
    rw [Finset.filter_ne' Finset.univ 0]
    simp [Fintype.card_fun, F2]
  have hcast : ((2 ^ n - 1 : ℕ) : F2) = 1 := by
    have hle : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.natCast_self]
    simp [hn.ne', ZModModule.neg_eq_self]
  have hsum :
      (∑ x : Fin n → F2, if ∀ i, x i = 0 then (0 : F2) else 1) =
        ∑ x : Fin n → F2, if x ≠ 0 then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnot : ¬∀ i, x i = 0 := fun hall => hx0 ((hzero x).mp hall)
      simp [hx0, hnot]
  calc
    _ = ∑ x : Fin n → F2, if x ≠ 0 then (1 : F2) else 0 := hsum
    _ = ((Finset.univ.filter fun x : Fin n → F2 => x ≠ 0).card : F2) := hcard
    _ = ((2 ^ n - 1 : ℕ) : F2) := by rw [hcount]
    _ = 1 := hcast

/-- Summing the specialization of any refutation gives one. -/
theorem sum_refutation_specialization {n : ℕ} (hn : 0 < n) (C : Poly n)
    (hC : IsRefutation C) :
    (∑ x : Fin n → F2, MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) C) = 1 := by
  simpa only [refutation_pointwise_or C hC] using sum_or_indicator hn

/-- The original and unit-placeholder slots associated with an input. -/
def inputUnitVar {n : ℕ} (p : Fin n × Bool) : Var n :=
  if p.2 then .unitClause p.1 else .input p.1

/-- A monomial below degree n omits both slots for some input. -/
theorem monomial_missing_input_unit {n : ℕ} (C : Poly n)
    (m : Var n →₀ ℕ) (hm : m ∈ C.support) (hdeg : C.totalDegree < n) :
    ∃ i : Fin n, m (.input i) = 0 ∧ m (.unitClause i) = 0 := by
  classical
  letI : Fintype (Var n) :=
    Fintype.ofInjective
      (fun v : Var n =>
        match v with
        | .input i => Sum.inl i
        | .longClause => Sum.inr (Sum.inl ())
        | .unitClause i => Sum.inr (Sum.inr (Sum.inl i))
        | .booleanAxiom i => Sum.inr (Sum.inr (Sum.inr i)))
      (by intro a b hab; cases a <;> cases b <;> simp_all)
  have htotal : (m.sum fun _ e => e) ≤ C.totalDegree := MvPolynomial.le_totalDegree hm
  have hpair :
      (∑ p : Fin n × Bool, m (inputUnitVar p)) =
        ∑ i : Fin n, (m (.input i) + m (.unitClause i)) := by
    rw [Fintype.sum_prod_type]
    simp [inputUnitVar, add_comm]
  have hbound :
      (∑ i : Fin n, (m (.input i) + m (.unitClause i))) ≤ (m.sum fun _ e => e) := by
    rw [← hpair]
    have hinj : Function.Injective (inputUnitVar (n := n)) := by
      intro a b hab
      cases a with
      | mk i bi =>
        cases b with
        | mk j bj =>
          cases bi <;> cases bj <;> simp_all [inputUnitVar]
    calc
      (∑ p : Fin n × Bool, m (inputUnitVar p)) =
          ∑ v ∈ (Finset.univ.image (inputUnitVar (n := n))), m v := by
            rw [Finset.sum_image (fun a ha b hb h => hinj h)]
      _ ≤ ∑ v ∈ (Finset.univ : Finset (Var n)), m v :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun _ _ => Finset.mem_univ _)
      _ = m.sum (fun _ e => e) := by
        symm
        exact Finsupp.sum_fintype m (fun _ e => e) (by intro _; rfl)
  by_contra hno
  push Not at hno
  have hlow : n ≤ ∑ i : Fin n, (m (.input i) + m (.unitClause i)) := by
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (m (.input i) + m (.unitClause i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hnonzero : m (.input i) ≠ 0 ∨ m (.unitClause i) ≠ 0 := by
          have h := hno i
          omega
        omega
  omega

/-- Toggle one Boolean input. -/
def flipInput {n : ℕ} (i : Fin n) (x : Fin n → F2) : Fin n → F2 :=
  Function.update x i (x i + 1)

theorem flipInput_involutive {n : ℕ} (i : Fin n) (x : Fin n → F2) :
    flipInput i (flipInput i x) = x := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [flipInput, Function.update_self]
    calc
      (x i + 1) + 1 = x i + (1 + 1) := by ac_rfl
      _ = x i := by rw [ZModModule.add_self 1]; simp
  · simp [flipInput, hji]

theorem flipInput_ne_self {n : ℕ} (i : Fin n) (x : Fin n → F2) :
    flipInput i x ≠ x := by
  intro h
  have hv := congrArg (fun y : Fin n → F2 => y i) h
  have hone : (1 : F2) = 0 := by
    have hv' : x i + 1 = x i + 0 := by simpa [flipInput] using hv
    exact add_left_cancel hv'
  exact one_ne_zero hone

/-- A monomial is unchanged by toggling a coordinate absent from both encodings. -/
theorem monomial_eval_flipInput {n : ℕ} (i : Fin n) (x : Fin n → F2)
    (m : Var n →₀ ℕ) (c : F2)
    (hinput : m (.input i) = 0) (hunit : m (.unitClause i) = 0) :
    MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint (flipInput i x))
        (MvPolynomial.monomial m c) =
      MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) (MvPolynomial.monomial m c) := by
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
  congr 1
  apply Finsupp.prod_congr
  intro v hv
  cases v with
  | input j =>
      by_cases hji : j = i
      · subst j
        have hne := Finsupp.mem_support_iff.mp hv
        rw [hinput] at hne
        exact (hne rfl).elim
      · simp [zeroPoint, flipInput, hji]
  | unitClause j =>
      by_cases hji : j = i
      · subst j
        have hne := Finsupp.mem_support_iff.mp hv
        rw [hunit] at hne
        exact (hne rfl).elim
      · simp [zeroPoint, flipInput, hji]
  | longClause => simp [zeroPoint]
  | booleanAxiom j => simp [zeroPoint]


/-- A monomial missing the paired slots has zero sum over the Boolean cube. -/
theorem monomial_cube_sum_zero {n : ℕ} (i : Fin n) (m : Var n →₀ ℕ) (c : F2)
    (hinput : m (.input i) = 0) (hunit : m (.unitClause i) = 0) :
    (∑ x : Fin n → F2,
      MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) (MvPolynomial.monomial m c)) = 0 := by
  classical
  apply Finset.sum_ninvolution (g := flipInput i)
  · intro x
    rw [monomial_eval_flipInput i x m c hinput hunit]
    exact ZModModule.add_self _
  · intro x hx hne
    exact (flipInput_ne_self i x) hne
  · intro x
    exact Finset.mem_univ _
  · intro x
    exact flipInput_involutive i x

/-- A monomial containing a placeholder killed by the specialization evaluates to zero. -/
theorem monomial_eval_zero_at_slot {n : ℕ} (x : Fin n → F2)
    (m : Var n →₀ ℕ) (c : F2) (v : Var n)
    (hv : m v ≠ 0) (hvalue : zeroPoint x v = 0) :
    MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x)
      (MvPolynomial.monomial m c) = 0 := by
  rw [MvPolynomial.eval₂_monomial]
  have hprod :
      m.prod (fun v e => zeroPoint x v ^ e) = 0 := by
    change (m.support.prod fun v => zeroPoint x v ^ m v) = 0
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv) (by simp [hvalue, hv])
  simp [hprod]

/-- Every support monomial of a degree-below-n polynomial sums to zero. -/
theorem monomial_specialization_sum_zero {n : ℕ} (C : Poly n)
    (m : Var n →₀ ℕ) (hm : m ∈ C.support) (hdeg : C.totalDegree < n) (c : F2) :
    (∑ x : Fin n → F2,
      MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) (MvPolynomial.monomial m c)) = 0 := by
  classical
  by_cases hl : m Var.longClause ≠ 0
  · apply Finset.sum_eq_zero
    intro x hx
    exact monomial_eval_zero_at_slot x m c Var.longClause hl (by simp [zeroPoint])
  · by_cases hb : ∃ i : Fin n, m (Var.booleanAxiom i) ≠ 0
    · obtain ⟨i, hi⟩ := hb
      apply Finset.sum_eq_zero
      intro x hx
      exact monomial_eval_zero_at_slot x m c (Var.booleanAxiom i) hi (by simp [zeroPoint])
    · obtain ⟨i, hinput, hunit⟩ := monomial_missing_input_unit C m hm hdeg
      exact monomial_cube_sum_zero i m c hinput hunit

/-- The non-linear degree obstruction: low-degree polynomials sum to zero after specialization. -/
theorem specialization_sum_zero_of_degree_lt {n : ℕ} (C : Poly n)
    (hdeg : C.totalDegree < n) :
    (∑ x : Fin n → F2, MvPolynomial.eval₂ (RingHom.id F2) (zeroPoint x) C) = 0 := by
  classical
  rw [MvPolynomial.as_sum C]
  simp only [MvPolynomial.eval₂_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  exact monomial_specialization_sum_zero C m hm hdeg (MvPolynomial.coeff m C)

/-- Exact minimum degree, including arbitrary non-linear IPS certificates. -/
theorem full_degree_bound_proof (n : ℕ) (hn : 0 < n) :
    CanonicalWitnessProperties n ∧
      (∀ C : Poly n, IsRefutation C → n ≤ C.totalDegree) := by
  constructor
  · exact canonicalWitnessProperties n hn
  · intro C hC
    by_contra hnot
    have hdeg : C.totalDegree < n := Nat.lt_of_not_ge hnot
    have hsumOne := sum_refutation_specialization hn C hC
    have hsumZero := specialization_sum_zero_of_degree_lt C hdeg
    rw [hsumZero] at hsumOne
    exact zero_ne_one hsumOne
#print axioms refutation_pointwise_or
#print axioms sum_or_indicator
#print axioms sum_refutation_specialization

#print axioms monomial_missing_input_unit
#print axioms flipInput_involutive
#print axioms monomial_cube_sum_zero
#print axioms monomial_specialization_sum_zero
#print axioms specialization_sum_zero_of_degree_lt
#print axioms full_degree_bound_proof

#print axioms unitProductCircuit_eval
#print axioms canonicalCircuit_eval
#print axioms unitProductCircuit_size
#print axioms canonicalCircuit_size
#print axioms canonicalCertificate_degree
#print axioms canonicalCertificate_refutation
#print axioms canonicalWitnessProperties

end IncidenceWidthOneIPS

theorem solution (n : ℕ) (hn : 0 < n) :
    IncidenceWidthOneIPS.CanonicalWitnessProperties n ∧
      (∀ C : IncidenceWidthOneIPS.Poly n,
        IncidenceWidthOneIPS.IsRefutation C → n ≤ C.totalDegree) :=
  IncidenceWidthOneIPS.full_degree_bound_proof n hn

#print axioms solution
