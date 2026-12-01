-- Prove2me | solution 1 for AffineSelectorPropagation.propagation_iff_independent_selectors
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T23:09:28.412005+00:00
-- url     : https://prove2.me/submissions/2024d104-7478-465d-b9dc-5236c11d98e2

import Definitions.hex_d6.hex_ef.Def_Def_AffineSelectorPropagation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharP.Algebra

-- OrderClosure

namespace AffineSelectorPropagation
noncomputable section

/-- Every legal insertion is already present in any closed legal terminal order. -/
theorem admissible_subset_closed {n m : ℕ} (I : Instance n m)
    (left right : List (Fin m)) (hl : admissibleOrder I left) (hr : closedOrder I right) :
    ∀ j ∈ left, j ∈ right := by
  have aux : ∀ p : ℕ, ∀ j : Fin m, left[p]? = some j → j ∈ right := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro j hj
      have hspan : rowSpan I (left.take p) ≤ rowSpan I right := by
        apply Submodule.span_le.mpr
        intro r hr'
        obtain ⟨j', hj', rfl⟩ := hr'
        apply Submodule.subset_span
        obtain ⟨q, hq, heq⟩ := List.mem_take_iff_getElem.mp hj'
        have hqp : q < p := lt_of_lt_of_le hq (Nat.min_le_left _ _)
        have hql : q < left.length := lt_of_lt_of_le hq (Nat.min_le_right _ _)
        have hopt : left[q]? = some j' := by
          rw [List.getElem?_eq_getElem hql, heq]
        exact ⟨j', ih q hqp j' hopt, rfl⟩
      have hd := hspan (hl.2 p j hj)
      by_contra hj'
      exact (hr j hj') hd
  intro j hj
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hj
  exact aux p j hp

/-- A contradiction reached by one legal order persists in every closed order. -/
theorem contradiction_of_closed_order {n m : ℕ} (I : Instance n m)
    (h : propagationContradiction I) (right : List (Fin m)) (hr : closedOrder I right) :
    constantOne n ∈ rowSpan I right := by
  obtain ⟨left, hl, hc⟩ := h
  have hsub := admissible_subset_closed I left right hl hr
  have hspan : rowSpan I left ≤ rowSpan I right := by
    apply Submodule.span_le.mpr
    intro r hr'
    obtain ⟨j, hj, rfl⟩ := hr'
    exact Submodule.subset_span ⟨j, hsub j hj, rfl⟩
  exact hspan hc

lemma admissible_append {n m : ℕ} (I : Instance n m) (order : List (Fin m))
    (horder : admissibleOrder I order) (j : Fin m) (hj : j ∉ order)
    (hd : difference I j ∈ rowSpan I order) :
    admissibleOrder I (order ++ [j]) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨horder.1, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    exact hj ((hab.trans hb) ▸ ha)
  · intro p k hk
    by_cases hp : p < order.length
    · have hk' : order[p]? = some k := by
        simpa only [List.getElem?_append_left hp] using hk
      rw [List.take_append_of_le_length (Nat.le_of_lt hp)]
      exact horder.2 p k hk'
    · have hbound := (List.getElem?_eq_some_iff.mp hk).1
      have hp' : p = order.length := by
        simp only [List.length_append, List.length_singleton] at hbound
        omega
      subst p
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hk
      subst k
      simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using hd

/-- Any legal order has a saturated extension, since indices cannot repeat. -/
theorem closed_admissible_exists {n m : ℕ} (I : Instance n m) :
    ∃ order, admissibleOrder I order ∧ closedOrder I order := by
  classical
  have go : ∀ fuel : ℕ, ∀ order : List (Fin m),
      admissibleOrder I order → m ≤ order.length + fuel →
      ∃ result, admissibleOrder I result ∧ closedOrder I result := by
    intro fuel
    induction fuel with
    | zero =>
      intro order horder hlen
      have hall : ∀ j : Fin m, j ∈ order := by
        intro j
        by_contra hj
        have hnd : (order ++ [j]).Nodup := by
          rw [List.nodup_append]
          refine ⟨horder.1, by simp, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          exact hj ((hab.trans hb) ▸ ha)
        have hcard := hnd.length_le_card
        simp only [List.length_append, List.length_singleton, Fintype.card_fin] at hcard
        omega
      refine ⟨order, horder, ?_⟩
      intro j hj
      exact (hj (hall j)).elim
    | succ fuel ih =>
      intro order horder hlen
      by_cases hc : closedOrder I order
      · exact ⟨order, horder, hc⟩
      · simp only [closedOrder, not_forall, _root_.not_imp, not_not] at hc
        obtain ⟨j, hj, hd⟩ := hc
        apply ih (order ++ [j]) (admissible_append I order horder j hj hd)
        simp only [List.length_append, List.length_singleton]
        omega
  apply go m []
  · simp [admissibleOrder]
  · simp

/-- Propagation is equivalent to success in every legal saturated order. -/
theorem propagation_iff_all_closed {n m : ℕ} (I : Instance n m) :
    propagationContradiction I ↔ ∀ order, admissibleOrder I order → closedOrder I order →
      constantOne n ∈ rowSpan I order := by
  constructor
  · intro h order _ hc
    exact contradiction_of_closed_order I h order hc
  · intro h
    obtain ⟨order, ha, hc⟩ := closed_admissible_exists I
    exact ⟨order, ha, h order ha hc⟩

#print axioms propagation_iff_all_closed

#print axioms admissible_subset_closed
#print axioms contradiction_of_closed_order
end
end AffineSelectorPropagation

-- SelectorAlgebra

namespace AffineSelectorPropagation
open MvPolynomial
open scoped BigOperators

lemma affinePolynomial_zero {n m : ℕ} :
    affinePolynomial (n := n) (m := m) 0 = 0 := by
  simp [affinePolynomial]

lemma affinePolynomial_add {n m : ℕ} (a b : AffineRow n) :
    affinePolynomial (n := n) (m := m) (a + b) = affinePolynomial a + affinePolynomial b := by
  simp [affinePolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma affinePolynomial_smul {n m : ℕ} (c : F2) (a : AffineRow n) :
    affinePolynomial (n := n) (m := m) (c • a) = MvPolynomial.C c * affinePolynomial a := by
  simp [affinePolynomial, Pi.smul_apply, smul_eq_mul, map_mul, mul_add,
    Finset.mul_sum, mul_assoc]

lemma selectorCertificate_zero {n m : ℕ} (I : Instance n m) :
    selectorCertificate I (fun _ => 0) = 0 := by
  simp [selectorCertificate]

lemma selectorCertificate_add {n m : ℕ} (I : Instance n m) (a b : Fin m → Selector m) :
    selectorCertificate I (fun j => a j + b j) =
      selectorCertificate I a + selectorCertificate I b := by
  simp [selectorCertificate, add_mul, Finset.sum_add_distrib]

lemma selectorCertificate_smul {n m : ℕ} (I : Instance n m) (c : F2)
    (a : Fin m → Selector m) :
    selectorCertificate I (fun j => MvPolynomial.C c * a j) =
      MvPolynomial.C c * selectorCertificate I a := by
  simp [selectorCertificate, Finset.mul_sum, mul_assoc]

lemma selectorCertificate_mul {n m : ℕ} (I : Instance n m) (p : Selector m)
    (a : Fin m → Selector m) :
    selectorCertificate I (fun j => p * a j) =
      MvPolynomial.rename Sum.inr p * selectorCertificate I a := by
  simp [selectorCertificate, Finset.mul_sum, mul_assoc]

/-- An active row representation uses only active selectors and variables,
and is multilinear and independent of each selector's own bit. -/
def ActiveRepresentation {n m : ℕ} (I : Instance n m)
    (active : Finset (Fin m)) (r : AffineRow n) : Prop :=
  ∃ lam : Fin m → Selector m,
    (∀ j, j ∉ active → lam j = 0) ∧
    (∀ i j, degreeOf i (lam j) ≤ 1) ∧
    (∀ j, degreeOf j (lam j) = 0) ∧
    (∀ i, i ∉ active → ∀ j, degreeOf i (lam j) = 0) ∧
    selectorCertificate I lam = affinePolynomial r

lemma active_rep_zero {n m : ℕ} (I : Instance n m) (active : Finset (Fin m)) :
    ActiveRepresentation I active 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · rw [selectorCertificate_zero, affinePolynomial_zero]

lemma active_rep_add {n m : ℕ} (I : Instance n m) (active : Finset (Fin m))
    {a b : AffineRow n} (ha : ActiveRepresentation I active a)
    (hb : ActiveRepresentation I active b) : ActiveRepresentation I active (a + b) := by
  obtain ⟨la, hav, had, hao, hau, hae⟩ := ha
  obtain ⟨lb, hbv, hbd, hbo, hbu, hbe⟩ := hb
  refine ⟨fun j => la j + lb j, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [hav j hj, hbv j hj]
  · intro i j
    exact (degreeOf_add_le i (la j) (lb j)).trans (max_le (had i j) (hbd i j))
  · intro j
    have h := degreeOf_add_le j (la j) (lb j)
    simpa [hao j, hbo j] using h
  · intro i hi j
    have h := degreeOf_add_le i (la j) (lb j)
    simpa [hau i hi j, hbu i hi j] using h
  · rw [selectorCertificate_add, hae, hbe, affinePolynomial_add]

lemma active_rep_smul {n m : ℕ} (I : Instance n m) (active : Finset (Fin m))
    (c : F2) {a : AffineRow n} (ha : ActiveRepresentation I active a) :
    ActiveRepresentation I active (c • a) := by
  obtain ⟨la, hav, had, hao, hau, hae⟩ := ha
  refine ⟨fun j => MvPolynomial.C c * la j, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [hav j hj]
  · intro i j
    have h := degreeOf_mul_le i (MvPolynomial.C c) (la j)
    have h' : degreeOf i (MvPolynomial.C c * la j) ≤ degreeOf i (la j) := by
      simpa using h
    exact h'.trans (had i j)
  · intro j
    have h := degreeOf_mul_le j (MvPolynomial.C c) (la j)
    simpa [hao j] using h
  · intro i hi j
    have h := degreeOf_mul_le i (MvPolynomial.C c) (la j)
    simpa [hau i hi j] using h
  · rw [selectorCertificate_smul, hae, affinePolynomial_smul]

noncomputable def activeRepresentationSpace {n m : ℕ} (I : Instance n m)
    (active : Finset (Fin m)) : Submodule F2 (AffineRow n) where
  carrier := ActiveRepresentation I active
  zero_mem' := active_rep_zero I active
  add_mem' := active_rep_add I active
  smul_mem' := active_rep_smul I active

lemma selectorCertificate_single {n m : ℕ} (I : Instance n m) (j : Fin m) :
    selectorCertificate I (fun k => if k = j then 1 else 0) = selectedRow I j := by
  classical
  simp [selectorCertificate]

lemma selectedRow_plus_difference {n m : ℕ} (I : Instance n m) (j : Fin m) :
    MvPolynomial.X (Sum.inr j) * affinePolynomial (difference I j) +
        selectedRow I j = affinePolynomial (I.row0 j) := by
  rw [difference, affinePolynomial_add]
  unfold selectedRow
  have htwo : (2 : Combined n m) = 0 := by
    calc
      (2 : Combined n m) = MvPolynomial.C (2 : F2) := (map_natCast MvPolynomial.C 2).symm
      _ = MvPolynomial.C 0 := congrArg MvPolynomial.C (show (2 : F2) = 0 by decide)
      _ = 0 := map_zero MvPolynomial.C
  ring_nf
  rw [htwo]
  simp

lemma affinePolynomial_constantOne {n m : ℕ} :
    affinePolynomial (m := m) (constantOne n) = 1 := by
  simp [affinePolynomial, constantOne]

#print axioms selectorCertificate_single
#print axioms selectedRow_plus_difference
#print axioms affinePolynomial_constantOne

#print axioms affinePolynomial_add
#print axioms affinePolynomial_smul
#print axioms selectorCertificate_add
#print axioms selectorCertificate_smul
#print axioms selectorCertificate_mul
end AffineSelectorPropagation

-- PropagationForward

namespace AffineSelectorPropagation
open MvPolynomial
open scoped BigOperators

lemma active_rep_mono {n m : ℕ} (I : Instance n m) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) {r : AffineRow n} (h : ActiveRepresentation I A r) :
    ActiveRepresentation I B r := by
  obtain ⟨lam, hv, hd, ho, hu, he⟩ := h
  refine ⟨lam, ?_, hd, ho, ?_, he⟩
  · intro j hj
    exact hv j (fun hjA => hj (hAB hjA))
  · intro i hi j
    exact hu i (fun hiA => hi (hAB hiA)) j

lemma active_rep_insert {n m : ℕ} (I : Instance n m) (A : Finset (Fin m))
    (j : Fin m) (hj : j ∉ A) (h : ActiveRepresentation I A (difference I j)) :
    ActiveRepresentation I (insert j A) (I.row0 j) := by
  classical
  obtain ⟨lam, hv, hd, ho, hu, he⟩ := h
  let l' : Fin m → Selector m := fun k => MvPolynomial.X j * lam k + if k = j then 1 else 0
  have hbase (i k : Fin m) : degreeOf i (MvPolynomial.X j * lam k) ≤ 1 := by
    have hmul := degreeOf_mul_le i (MvPolynomial.X j) (lam k)
    by_cases hij : i = j
    · subst i
      have hz := hu j hj k
      simpa [hz] using hmul
    · have hz : degreeOf i (MvPolynomial.X j : Selector m) = 0 := degreeOf_X_of_ne hij
      have hb : degreeOf i (MvPolynomial.X j * lam k) ≤ degreeOf i (lam k) := by
        simpa [hz] using hmul
      exact hb.trans (hd i k)
  have hconstant (i k : Fin m) : degreeOf i (if k = j then (1 : Selector m) else 0) = 0 := by
    split_ifs <;> simp
  refine ⟨l', ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkj : k ≠ j := by intro heq; subst k; exact hk (Finset.mem_insert_self j A)
    have hkA : k ∉ A := by intro hm; exact hk (Finset.mem_insert_of_mem hm)
    simp [l', hv k hkA, hkj]
  · intro i k
    have hsum := degreeOf_add_le i (MvPolynomial.X j * lam k)
      (if k = j then (1 : Selector m) else 0)
    exact hsum.trans (by rw [hconstant]; simpa using hbase i k)
  · intro k
    by_cases hkj : k = j
    · subst k
      simp [l', hv j hj]
    · have hmul := degreeOf_mul_le k (MvPolynomial.X j) (lam k)
      have hz : degreeOf k (MvPolynomial.X j : Selector m) = 0 := degreeOf_X_of_ne hkj
      have hprod : degreeOf k (MvPolynomial.X j * lam k) = 0 := by simpa [hz, ho k] using hmul
      have hsum := degreeOf_add_le k (MvPolynomial.X j * lam k)
        (if k = j then (1 : Selector m) else 0)
      simpa [l', hprod, hconstant] using hsum
  · intro i hi k
    have hij : i ≠ j := by intro heq; subst i; exact hi (Finset.mem_insert_self j A)
    have hiA : i ∉ A := by intro hm; exact hi (Finset.mem_insert_of_mem hm)
    have hmul := degreeOf_mul_le i (MvPolynomial.X j) (lam k)
    have hz : degreeOf i (MvPolynomial.X j : Selector m) = 0 := degreeOf_X_of_ne hij
    have hprod : degreeOf i (MvPolynomial.X j * lam k) = 0 := by simpa [hz, hu i hiA k] using hmul
    have hsum := degreeOf_add_le i (MvPolynomial.X j * lam k)
      (if k = j then (1 : Selector m) else 0)
    simpa [l', hprod, hconstant] using hsum
  · dsimp [l']
    rw [selectorCertificate_add, selectorCertificate_mul, selectorCertificate_single, he]
    simpa only [rename_X] using selectedRow_plus_difference I j

theorem admissible_order_represented {n m : ℕ} (I : Instance n m) :
    ∀ order : List (Fin m), admissibleOrder I order →
      ∀ j ∈ order, ActiveRepresentation I order.toFinset (I.row0 j) := by
  classical
  intro order
  induction order using List.reverseRecOn with
  | nil =>
      intro _ j hj
      simp at hj
  | append_singleton order j ih =>
      intro horder
      have hnodup : order.Nodup := (List.nodup_append.mp horder.1).1
      have hj : j ∉ order := by
        intro hjmem
        have hd := (List.nodup_append.mp horder.1).2.2
        exact hd j hjmem j (by simp) rfl
      have hpre : admissibleOrder I order := by
        refine ⟨hnodup, ?_⟩
        intro p k hk
        have hp : p < order.length := (List.getElem?_eq_some_iff.mp hk).1
        have hopt : (order ++ [j])[p]? = some k := by
          simpa only [List.getElem?_append_left hp] using hk
        have hspan := horder.2 p k hopt
        simpa only [List.take_append_of_le_length (Nat.le_of_lt hp)] using hspan
      have hdiff : difference I j ∈ rowSpan I order := by
        have hopt : (order ++ [j])[order.length]? = some j := by simp
        have hspan := horder.2 order.length j hopt
        simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using hspan
      have hspan : rowSpan I order ≤ activeRepresentationSpace I order.toFinset := by
        apply Submodule.span_le.mpr
        intro r hr
        obtain ⟨k, hk, rfl⟩ := hr
        exact ih hpre k hk
      have hrepr := hspan hdiff
      have hfin : (order ++ [j]).toFinset = insert j order.toFinset := by
        ext k
        simp [or_comm]
      intro k hk
      rw [hfin]
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact active_rep_mono I (Finset.subset_insert j _) (ih hpre k hk)
      · apply active_rep_insert I order.toFinset k
        · simpa using hj
        · exact hrepr

theorem propagation_implies_selector {n m : ℕ} (I : Instance n m) :
    propagationContradiction I → selectorFeasible I := by
  intro ⟨order, horder, hcontr⟩
  have hspan : rowSpan I order ≤ activeRepresentationSpace I order.toFinset := by
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨j, hj, rfl⟩ := hr
    exact admissible_order_represented I order horder j hj
  obtain ⟨lam, _, hd, ho, _, he⟩ := hspan hcontr
  refine ⟨lam, ?_, ho, ?_⟩
  · intro j i
    exact hd i j
  · simpa only [affinePolynomial_constantOne] using he

#print axioms active_rep_insert
end AffineSelectorPropagation

-- AffineEvaluation

namespace AffineSelectorPropagation

/-- Evaluation of a formally affine row over the base field. -/
def rowEval {n : ℕ} (a : AffineRow n) (x : Fin n → F2) : F2 :=
  a (Fin.last n) + ∑ i : Fin n, a i.castSucc * x i

/-- A point satisfies every row already activated by propagation. -/
def satisfiesRows {n : ℕ} (W : Submodule F2 (AffineRow n)) (x : Fin n → F2) : Prop :=
  ∀ a ∈ W, rowEval a x = 0

end AffineSelectorPropagation

-- LinearWitness

namespace AffineSelectorPropagation

noncomputable section

/-- Extract the variable assignment represented by a linear functional whose
constant-coordinate value is one. -/
def assignmentOfLinearFunctional {n : ℕ}
    (L : AffineRow n →ₗ[F2] F2) : Fin n → F2 :=
  fun i => L (Pi.single i.castSucc 1)

/-- Every affine row is the sum of its constant coordinate and its variable
coordinates in the standard coordinate basis. -/
private theorem affineRow_coordinate_expansion {n : ℕ} (r : AffineRow n) :
    r (Fin.last n) • constantOne n +
      ∑ i : Fin n, r i.castSucc • (Pi.single i.castSucc (1 : F2)) = r := by
  funext j
  induction j using Fin.lastCases with
  | last =>
      simp [constantOne]
  | cast j =>
      simp [constantOne, Pi.single_apply]

/-- A linear functional normalized on the constant row is evaluation at the
assignment given by its values on the variable-coordinate rows. -/
theorem linearFunctional_eq_rowEval {n : ℕ}
    (L : AffineRow n →ₗ[F2] F2) (hL : L (constantOne n) = 1) (r : AffineRow n) :
    L r = rowEval r (assignmentOfLinearFunctional L) := by
  have hexp := affineRow_coordinate_expansion r
  have h := congrArg L hexp
  rw [L.map_add, L.map_smul, hL] at h
  simp only [map_sum, map_smul] at h
  rw [← h]
  simp [rowEval, assignmentOfLinearFunctional]

/-- If the constant row is outside a subspace, a separating functional gives
an assignment satisfying that subspace. -/
theorem satisfiesRows_exists_of_constantOne_not_mem {n : ℕ}
    (W : Submodule F2 (AffineRow n)) (hc : constantOne n ∉ W) :
    ∃ x : Fin n → F2, satisfiesRows W x := by
  let Q := AffineRow n ⧸ W
  letI : Module.IsTorsionFree F2 Q :=
    Module.IsTorsionFree.of_smul_eq_zero (R := F2) (M := Q) (by
      intro r z hz
      rcases smul_eq_zero.mp hz with hr | hz
      · exact Or.inl hr
      · exact Or.inr hz)
  let q := W.mkQ
  have hq : q (constantOne n) ≠ 0 := by
    simpa [q] using hc
  have hli : LinearIndepOn F2 (fun _ : Unit => q (constantOne n)) {()} := by
    rw [linearIndepOn_singleton_iff]
    exact hq
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hli
  have hf1 : f (q (constantOne n)) = 1 := hf () (by simp)
  let L : AffineRow n →ₗ[F2] F2 := f.comp q
  have hL1 : L (constantOne n) = 1 := hf1
  refine ⟨assignmentOfLinearFunctional L, ?_⟩
  intro a ha
  rw [← linearFunctional_eq_rowEval L hL1 a]
  have hqa : q a = 0 := by
    simpa [q] using (Submodule.Quotient.mk_eq_zero W).2 ha
  simp [L, hqa]

private theorem exists_dual_one_two {V : Type*} [AddCommGroup V] [Module F2 V]
    [Module.IsTorsionFree F2 V] (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : Module.Dual F2 V, f a = 1 ∧ f b = 1 := by
  by_cases hab : a = b
  · have hli : LinearIndepOn F2 (fun _ : Unit => a) {()} := by
      rw [linearIndepOn_singleton_iff]
      exact ha
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hli
    exact ⟨f, hf () (by simp), by simpa [hab] using hf () (by simp)⟩
  · let v : Bool → V := fun i => if i then b else a
    have hbase : LinearIndepOn F2 v {false} := by
      rw [linearIndepOn_singleton_iff]
      exact ha
    have hspan : v true ∉ Submodule.span F2 (v '' ({false} : Set Bool)) := by
      rw [Set.image_singleton, Submodule.mem_span_singleton]
      rintro ⟨r, hr⟩
      fin_cases r
      · change (0 : F2) • a = b at hr
        have hzero : b = 0 := by simpa using hr.symm
        exact hb hzero
      · change (1 : F2) • a = b at hr
        have heq : a = b := by simpa using hr
        exact hab heq
    have hli : LinearIndepOn F2 v Set.univ := by
      have h := (linearIndepOn_insert (f := v) (s := ({false} : Set Bool))
        (a := true) (by simp)).2 ⟨hbase, hspan⟩
      have hinv : insert true ({false} : Set Bool) = Set.univ := by
        ext i
        cases i <;> simp
      rw [hinv] at h
      exact h
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hli
    exact ⟨f, by simpa [v] using hf false (by simp),
      by simpa [v] using hf true (by simp)⟩

/-- In a closed order, each unactivated difference has a satisfying
assignment on which it evaluates to one. -/
theorem exists_satisfying_assignment_with_difference_one {n m : ℕ}
    (I : Instance n m) (order : List (Fin m))
    (hc : constantOne n ∉ rowSpan I order)
    (hclosed : closedOrder I order) (j : Fin m) (hj : j ∉ order) :
    ∃ x : Fin n → F2,
      satisfiesRows (rowSpan I order) x ∧
        rowEval (difference I j) x = 1 := by
  let W := rowSpan I order
  let Q := AffineRow n ⧸ W
  letI : Module.IsTorsionFree F2 Q :=
    Module.IsTorsionFree.of_smul_eq_zero (R := F2) (M := Q) (by
      intro r z hz
      rcases smul_eq_zero.mp hz with hr | hz
      · exact Or.inl hr
      · exact Or.inr hz)
  let q := W.mkQ
  have hqc : q (constantOne n) ≠ 0 := by
    simpa [q, W] using hc
  have hqd : q (difference I j) ≠ 0 := by
    have hd : difference I j ∉ W := hclosed j hj
    simpa [q, W] using hd
  obtain ⟨f, hfc, hfd⟩ :=
    exists_dual_one_two (q (constantOne n)) (q (difference I j)) hqc hqd
  let L : AffineRow n →ₗ[F2] F2 := f.comp q
  have hL1 : L (constantOne n) = 1 := hfc
  refine ⟨assignmentOfLinearFunctional L, ?_, ?_⟩
  · intro a ha
    rw [← linearFunctional_eq_rowEval L hL1 a]
    have hqa : q a = 0 := by
      simpa [q, W] using (Submodule.Quotient.mk_eq_zero W).2 ha
    simp [L, hqa]
  · rw [← linearFunctional_eq_rowEval L hL1 (difference I j)]
    exact hfd


end
end AffineSelectorPropagation

-- ClosedWitness

namespace AffineSelectorPropagation

noncomputable section

/-- Collect a base solution and one solution for every inactive difference.
For active indices, reuse the base solution. -/
theorem exists_closed_order_witness_family {n m : ℕ}
    (I : Instance n m) (order : List (Fin m))
    (hc : constantOne n ∉ rowSpan I order)
    (hclosed : closedOrder I order) :
    ∃ x₀ : Fin n → F2, ∃ xj : Fin m → Fin n → F2,
      satisfiesRows (rowSpan I order) x₀ ∧
      (∀ j, satisfiesRows (rowSpan I order) (xj j)) ∧
      (∀ j, j ∉ order → rowEval (difference I j) (xj j) = 1) ∧
      (∀ j, j ∈ order → xj j = x₀) := by
  classical
  obtain ⟨x₀, hx₀⟩ := satisfiesRows_exists_of_constantOne_not_mem
    (rowSpan I order) hc
  let xj : Fin m → Fin n → F2 := fun j =>
    if hj : j ∈ order then x₀ else
      Classical.choose (exists_satisfying_assignment_with_difference_one
        I order hc hclosed j hj)
  have hxj : ∀ j, satisfiesRows (rowSpan I order) (xj j) := by
    intro j
    by_cases hj : j ∈ order
    · simp [xj, hj, hx₀]
    · have hspec := Classical.choose_spec
        (exists_satisfying_assignment_with_difference_one I order hc hclosed j hj)
      simpa [xj, hj] using hspec.1
  have hdiff : ∀ j, j ∉ order → rowEval (difference I j) (xj j) = 1 := by
    intro j hj
    have hspec := Classical.choose_spec
      (exists_satisfying_assignment_with_difference_one I order hc hclosed j hj)
    simpa [xj, hj] using hspec.2
  have hactive : ∀ j, j ∈ order → xj j = x₀ := by
    intro j hj
    simp [xj, hj]
  exact ⟨x₀, xj, hx₀, hxj, hdiff, hactive⟩

end
end AffineSelectorPropagation

-- FractionalWitness

namespace AffineSelectorPropagation

open MvPolynomial
open scoped BigOperators

/-- Any algebraic evaluation that annihilates every selected row rules out a
selector certificate for one.  The fractional-point construction supplies
such an evaluation by choosing the selector coordinates to cancel each row. -/
theorem not_selectorFeasible_of_selectedRows_vanish
    {n m : ℕ} (I : Instance n m) {K : Type*}
    [CommSemiring K] [Nontrivial K] [Algebra F2 K]
    (φ : Combined n m →ₐ[F2] K)
    (hvanish : ∀ j, φ (selectedRow I j) = 0) :
    ¬ selectorFeasible I := by
  rintro ⟨lam, _, _, hcert⟩
  have h := congrArg φ hcert
  rw [map_one] at h
  simp only [selectorCertificate, map_sum, map_mul, hvanish, mul_zero,
    Finset.sum_const_zero] at h
  exact (one_ne_zero : (1 : K) ≠ 0) h.symm

/-- Evaluation of an affine row at a point over an extension algebra. -/
def rowEvalOver {n : ℕ} {K : Type*} [Semiring K] [Algebra F2 K]
    (a : AffineRow n) (x : Fin n → K) : K :=
  algebraMap F2 K (a (Fin.last n)) +
    ∑ i : Fin n, algebraMap F2 K (a i.castSucc) * x i

/-- The affine interpolation point in the polynomial ring on selector bits. -/
noncomputable def genericPoint {n m : ℕ} (x₀ : Fin n → F2) (xj : Fin m → Fin n → F2) :
    Fin n → MvPolynomial (Fin m) F2 :=
  fun i => MvPolynomial.C (x₀ i) +
    ∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (xj j i - x₀ i)

lemma eval_genericPoint {n m : ℕ} (x₀ : Fin n → F2)
    (xj : Fin m → Fin n → F2) (j : Fin m) (i : Fin n) :
    MvPolynomial.eval (fun k => if k = j then 1 else 0)
        (genericPoint x₀ xj i) = xj j i := by
  classical
  simp [genericPoint]

lemma rowEvalOver_algebraMap {n : ℕ} {P K : Type*}
    [CommSemiring P] [CommSemiring K] [Algebra F2 P] [Algebra P K]
    [Algebra F2 K] [IsScalarTower F2 P K]
    (a : AffineRow n) (x : Fin n → P) :
    rowEvalOver a (fun i => algebraMap P K (x i)) =
      algebraMap P K (rowEvalOver a x) := by
  simp only [rowEvalOver, map_add, map_sum, map_mul]
  simp_rw [IsScalarTower.algebraMap_apply F2 P K]




/-- Specializing the interpolation variables to the j-th basis vector
recovers the j-th supplied point. -/
theorem generic_difference_eval {n m : ℕ} (I : Instance n m)
    (x₀ : Fin n → F2) (xj : Fin m → Fin n → F2) (j : Fin m) :
    MvPolynomial.eval (fun k => if k = j then 1 else 0)
        (rowEvalOver (difference I j) (genericPoint x₀ xj)) =
      rowEval (difference I j) (xj j) := by
  simp [rowEvalOver, rowEval, eval_genericPoint, map_sum, map_mul]

theorem generic_difference_ne_zero {n m : ℕ} (I : Instance n m)
    (x₀ : Fin n → F2) (xj : Fin m → Fin n → F2) (j : Fin m)
    (h : rowEval (difference I j) (xj j) = 1) :
    rowEvalOver (difference I j) (genericPoint x₀ xj) ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fun k => if k = j then 1 else 0)) hz
  rw [generic_difference_eval] at he
  rw [h] at he
  norm_num at he


theorem generic_difference_ne_zero_fraction {n m : ℕ}
    (I : Instance n m) (x₀ : Fin n → F2) (xj : Fin m → Fin n → F2)
    (j : Fin m) (h : rowEval (difference I j) (xj j) = 1)
    {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin m) F2) K]
    [IsFractionRing (MvPolynomial (Fin m) F2) K] :
    algebraMap (MvPolynomial (Fin m) F2) K
      (rowEvalOver (difference I j) (genericPoint x₀ xj)) ≠ 0 := by
  intro hz
  have hp := generic_difference_ne_zero I x₀ xj j h
  apply hp
  exact (IsFractionRing.injective (MvPolynomial (Fin m) F2) K) (by simpa using hz)

/-- Active indices use the base point as their interpolation point; each
inactive difference remains nonzero by its own basis-vector specialization. -/
theorem generic_inactive_differences_ne_zero {n m : ℕ}
    (I : Instance n m) (order : Finset (Fin m)) (x₀ : Fin n → F2)
    (witness : Fin m → Fin n → F2)
    (hw : ∀ j, j ∉ order → rowEval (difference I j) (witness j) = 1) :
    ∀ j, j ∉ order →
      rowEvalOver (difference I j)
        (genericPoint x₀ (fun k => if k ∈ order then x₀ else witness k)) ≠ 0 := by
  intro j hj
  apply generic_difference_ne_zero I x₀
    (fun k => if k ∈ order then x₀ else witness k) j
  simpa [hj] using hw j hj

/-- The same inactive denominators stay nonzero in any fraction field of the
polynomial ring. -/
theorem generic_inactive_differences_ne_zero_fraction {n m : ℕ}
    (I : Instance n m) (order : Finset (Fin m)) (x₀ : Fin n → F2)
    (witness : Fin m → Fin n → F2)
    (hw : ∀ j, j ∉ order → rowEval (difference I j) (witness j) = 1)
    {K : Type*} [Field K]
    [Algebra (MvPolynomial (Fin m) F2) K]
    [IsFractionRing (MvPolynomial (Fin m) F2) K] :
    ∀ j, j ∉ order →
      algebraMap (MvPolynomial (Fin m) F2) K
        (rowEvalOver (difference I j)
          (genericPoint x₀ (fun k => if k ∈ order then x₀ else witness k))) ≠ 0 := by
  intro j hj
  apply generic_difference_ne_zero_fraction I x₀
    (fun k => if k ∈ order then x₀ else witness k) j
  · simpa [hj] using hw j hj

/-- A point and selector values cancelling all rows induce the evaluation
needed above, independently of any polynomial degree restrictions. -/
theorem not_selectorFeasible_of_cancelling_point
    {n m : ℕ} (I : Instance n m) {K : Type*}
    [CommSemiring K] [Nontrivial K] [Algebra F2 K]
    (x : Fin n → K) (t : Fin m → K)
    (hcancel : ∀ j,
      rowEvalOver (I.row0 j) x +
        t j * rowEvalOver (difference I j) x = 0) :
    ¬ selectorFeasible I := by
  let φ : Combined n m →ₐ[F2] K :=
    MvPolynomial.aeval (fun v : Fin n ⊕ Fin m =>
      Sum.elim x t v)
  apply not_selectorFeasible_of_selectedRows_vanish I φ
  intro j
  have hd : rowEvalOver (difference I j) x =
      rowEvalOver (I.row0 j) x + rowEvalOver (I.row1 j) x := by
    simp [rowEvalOver, difference, Finset.sum_add_distrib, add_mul] <;> ring
  have hc := hcancel j
  rw [hd] at hc
  simpa [φ, selectedRow, affinePolynomial, rowEvalOver] using hc


/-- Final cancellation step when the generic point and its inactive
denominators are already interpreted in the fraction field. -/
theorem not_selectorFeasible_of_fractionalRowVanishing {n m : ℕ}
    (I : Instance n m) (active : Finset (Fin m)) {K : Type*}
    [Field K] [Algebra F2 K]
    (x : Fin n → K)
    (hrow : ∀ j, j ∈ active → rowEvalOver (I.row0 j) x = 0)
    (hdiff : ∀ j, j ∈ active → rowEvalOver (difference I j) x = 0)
    (hden : ∀ j, j ∉ active → rowEvalOver (difference I j) x ≠ 0)
    : ¬ selectorFeasible I := by
  let r : Fin m → K := fun j => rowEvalOver (I.row0 j) x
  let d : Fin m → K := fun j => rowEvalOver (difference I j) x
  let t : Fin m → K := fun j => if j ∈ active then 0 else r j / d j
  have hcancel : ∀ j,
      rowEvalOver (I.row0 j) x + t j * rowEvalOver (difference I j) x = 0 := by
    intro j
    change r j + t j * d j = 0
    by_cases hj : j ∈ active
    · have hr : r j = 0 := hrow j hj
      have hd : d j = 0 := hdiff j hj
      simp [t, hj, hr, hd]
    · have hmul : r j / d j * d j = r j := div_mul_cancel₀ _ (hden j hj)
      have htwo : (2 : K) = 0 := by
        calc
          (2 : K) = algebraMap F2 K (2 : F2) :=
            (map_natCast (algebraMap F2 K) 2).symm
          _ = 0 := by rw [show (2 : F2) = 0 by decide, map_zero]
      rw [show t j = r j / d j by simp [t, hj], hmul]
      rw [← two_mul, htwo, zero_mul]
  exact not_selectorFeasible_of_cancelling_point I x t hcancel

end AffineSelectorPropagation

-- GenericRowEval

namespace AffineSelectorPropagation

open MvPolynomial
open scoped BigOperators

private lemma f2_add_self (x : F2) : x + x = 0 :=
  ZModModule.add_self x

private lemma f2_neg_self (x : F2) : -x = x :=
  ZModModule.neg_eq_self x

/-- The polynomial ring used to interpolate affine points. -/
abbrev GenericPoly (m : ℕ) := MvPolynomial (Fin m) F2

/-- Its fraction ring. -/
abbrev GenericFrac (m : ℕ) := FractionRing (GenericPoly m)

/-- Evaluating an affine row at the generic interpolation point separates its
base value from the selector-variable contributions in the fraction field. -/
theorem rowEvalOver_genericPoint_fraction {n m : ℕ}
    (a : AffineRow n) (x₀ : Fin n → F2) (xj : Fin m → Fin n → F2) :
    rowEvalOver (K := GenericFrac m) a
        (fun i => algebraMap (GenericPoly m) (GenericFrac m) (genericPoint x₀ xj i)) =
      algebraMap F2 (GenericFrac m) (rowEval a x₀) +
        ∑ j : Fin m,
          algebraMap (GenericPoly m) (GenericFrac m) (MvPolynomial.X j) *
            algebraMap F2 (GenericFrac m) (rowEval a (xj j) + rowEval a x₀) := by
  classical
  let P := GenericPoly m
  let K := GenericFrac m
  have hmap : algebraMap F2 (GenericPoly m) = MvPolynomial.C (σ := Fin m) :=
    MvPolynomial.algebraMap_eq F2 (Fin m)
  have hpoly :
      rowEvalOver (K := P) a (genericPoint x₀ xj) =
        MvPolynomial.C (σ := Fin m) (rowEval a x₀) +
          ∑ j : Fin m, MvPolynomial.X j *
            MvPolynomial.C (σ := Fin m) (rowEval a (xj j) + rowEval a x₀) := by
    have hbase : MvPolynomial.C (σ := Fin m) (rowEval a x₀) =
        MvPolynomial.C (σ := Fin m) (a (Fin.last n)) +
          ∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
            MvPolynomial.C (σ := Fin m) (x₀ i) := by
      simp [rowEval, map_add, map_sum, map_mul, MvPolynomial.algebraMap_eq]
    have hdeltaF2 (j : Fin m) :
        rowEval a (xj j) + rowEval a x₀ =
          ∑ i : Fin n, a i.castSucc * (xj j i - x₀ i) := by
      simp [rowEval, Finset.sum_add_distrib, sub_eq_add_neg,
        f2_neg_self, mul_add]
      calc
        _ = (a (Fin.last n) + a (Fin.last n)) +
              (∑ i : Fin n, a i.castSucc * xj j i +
                ∑ i : Fin n, a i.castSucc * x₀ i) := by ac_rfl
        _ = _ := by rw [f2_add_self, zero_add]
    have hdelta (j : Fin m) :
        MvPolynomial.C (σ := Fin m) (rowEval a (xj j) + rowEval a x₀) =
          ∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
            MvPolynomial.C (σ := Fin m) (xj j i - x₀ i) := by
      simpa only [map_sum, map_mul] using
        congrArg (MvPolynomial.C (σ := Fin m)) (hdeltaF2 j)
    have hcross :
        (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
          (∑ j : Fin m, MvPolynomial.X j *
            MvPolynomial.C (σ := Fin m) (xj j i - x₀ i))) =
          ∑ j : Fin m, MvPolynomial.X j *
            (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
              MvPolynomial.C (σ := Fin m) (xj j i - x₀ i)) := by
      calc
        _ = ∑ i : Fin n, ∑ j : Fin m,
              (MvPolynomial.C (σ := Fin m) (a i.castSucc) * MvPolynomial.X j) *
                MvPolynomial.C (σ := Fin m) (xj j i - x₀ i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
        _ = ∑ j : Fin m, ∑ i : Fin n,
              (MvPolynomial.C (σ := Fin m) (a i.castSucc) * MvPolynomial.X j) *
                MvPolynomial.C (σ := Fin m) (xj j i - x₀ i) := by
          rw [Finset.sum_comm]
        _ = _ := by
          refine Finset.sum_congr rfl ?_
          intro j _
          calc
            _ = ∑ i : Fin n,
                MvPolynomial.X j *
                  (MvPolynomial.C (σ := Fin m) (a i.castSucc) *
                    MvPolynomial.C (σ := Fin m) (xj j i - x₀ i)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
            _ = MvPolynomial.X j *
                (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
                  MvPolynomial.C (σ := Fin m) (xj j i - x₀ i)) := by
              rw [Finset.mul_sum]
    have hmap' : algebraMap F2 P = MvPolynomial.C (σ := Fin m) := by
      simpa [P] using hmap
    calc
      rowEvalOver (K := P) a (genericPoint x₀ xj) =
          MvPolynomial.C (σ := Fin m) (a (Fin.last n)) +
            (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
              MvPolynomial.C (σ := Fin m) (x₀ i)) +
            (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
              (∑ j : Fin m, MvPolynomial.X j *
                MvPolynomial.C (σ := Fin m) (xj j i - x₀ i))) := by
        simp only [P, rowEvalOver, genericPoint, map_add, map_sum, map_mul]
        rw [hmap']
        conv_lhs => simp only [mul_add]
        rw [Finset.sum_add_distrib]
        ac_rfl
      _ = MvPolynomial.C (σ := Fin m) (rowEval a x₀) +
          (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
            (∑ j : Fin m, MvPolynomial.X j *
              MvPolynomial.C (σ := Fin m) (xj j i - x₀ i))) := by
        calc
          _ = (MvPolynomial.C (σ := Fin m) (a (Fin.last n)) +
              ∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
                MvPolynomial.C (σ := Fin m) (x₀ i)) +
              (∑ i : Fin n, MvPolynomial.C (σ := Fin m) (a i.castSucc) *
                (∑ j : Fin m, MvPolynomial.X j *
                  MvPolynomial.C (σ := Fin m) (xj j i - x₀ i))) := by ac_rfl
          _ = _ := by rw [← hbase]
      _ = MvPolynomial.C (σ := Fin m) (rowEval a x₀) +
          ∑ j : Fin m, MvPolynomial.X j *
            MvPolynomial.C (σ := Fin m) (rowEval a (xj j) + rowEval a x₀) := by
        rw [hcross]
        simp_rw [← hdelta]
  rw [rowEvalOver_algebraMap (P := GenericPoly m) (K := GenericFrac m)]
  rw [hpoly]
  simp only [map_add, map_sum, map_mul]
  rw [← hmap]
  simp_rw [IsScalarTower.algebraMap_apply F2 (GenericPoly m) (GenericFrac m)]

end AffineSelectorPropagation

-- AffineReverseComplete

namespace AffineSelectorPropagation

open MvPolynomial
open scoped BigOperators

private theorem difference_mem_rowSpan_of_mem_order {n m : ℕ}
    (I : Instance n m) (order : List (Fin m)) (horder : admissibleOrder I order)
    {j : Fin m} (hj : j ∈ order) : difference I j ∈ rowSpan I order := by
  classical
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hj
  have hspan : rowSpan I (order.take p) ≤ rowSpan I order := by
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨k, hk, rfl⟩ := hr
    obtain ⟨q, hq, heq⟩ := List.mem_take_iff_getElem.mp hk
    have hqp : q < p := lt_of_lt_of_le hq (Nat.min_le_left _ _)
    have hql : q < order.length := lt_of_lt_of_le hq (Nat.min_le_right _ _)
    have hopt : order[q]? = some k := by
      rw [List.getElem?_eq_getElem hql, heq]
    exact Submodule.subset_span ⟨k, List.mem_iff_getElem?.mpr ⟨q, hopt⟩, rfl⟩
  exact hspan (horder.2 p j hp)

/-- A selector-feasible instance has the constant affine row in the span of
any closed admissible order. -/
theorem selectorFeasible_constantOne_mem_of_closedOrder {n m : ℕ}
    (I : Instance n m) (order : List (Fin m))
    (horder : admissibleOrder I order) (hclosed : closedOrder I order)
    (hsel : selectorFeasible I) :
    constantOne n ∈ rowSpan I order := by
  classical
  by_contra hc
  obtain ⟨x₀, xj, hx₀, hxj, hdiff, hactive⟩ :=
    exists_closed_order_witness_family I order hc hclosed
  let active := order.toFinset
  let x : Fin n → GenericFrac m := fun i =>
    algebraMap (GenericPoly m) (GenericFrac m) (genericPoint x₀ xj i)
  have hzero (a : AffineRow n) (ha : a ∈ rowSpan I order) :
      rowEvalOver (K := GenericFrac m) a x = 0 := by
    rw [rowEvalOver_genericPoint_fraction]
    have hbase : rowEval a x₀ = 0 := hx₀ a ha
    have hterms : ∀ k : Fin m, rowEval a (xj k) + rowEval a x₀ = 0 := by
      intro k
      rw [hxj k a ha, hbase]
      simp
    have hpoint : ∀ k : Fin m, rowEval a (xj k) = 0 := by
      intro k
      simpa [hbase] using hterms k
    simp [hbase, hpoint]
  have hrow : ∀ j, j ∈ active →
      rowEvalOver (K := GenericFrac m) (I.row0 j) x = 0 := by
    intro j hj
    apply hzero
    apply Submodule.subset_span
    exact ⟨j, (List.mem_toFinset.mp hj), rfl⟩
  have hdiffActive : ∀ j, j ∈ active →
      rowEvalOver (K := GenericFrac m) (difference I j) x = 0 := by
    intro j hj
    apply hzero
    exact difference_mem_rowSpan_of_mem_order I order horder (List.mem_toFinset.mp hj)
  have hden : ∀ j, j ∉ active →
      rowEvalOver (K := GenericFrac m) (difference I j) x ≠ 0 := by
    intro j hj
    have hp := generic_difference_ne_zero_fraction I x₀ xj j (hdiff j (by
      simpa [active] using hj)) (K := GenericFrac m)
    rw [rowEvalOver_algebraMap (P := GenericPoly m) (K := GenericFrac m)]
    simpa [x] using hp
  have hnot := not_selectorFeasible_of_fractionalRowVanishing
    I active x hrow hdiffActive hden
  exact hnot hsel

/-- The reverse implication from selector feasibility to propagation
contradiction, with no strengthening of the published statement. -/
theorem selectorFeasible_implies_propagationContradiction {n m : ℕ}
    (I : Instance n m) (hsel : selectorFeasible I) : propagationContradiction I := by
  obtain ⟨order, horder, hclosed⟩ := closed_admissible_exists I
  exact ⟨order, horder,
    selectorFeasible_constantOne_mem_of_closedOrder I order horder hclosed hsel⟩

end AffineSelectorPropagation

-- AffineIntegration

namespace AffineSelectorPropagation

/-- Once the reverse implication has been established, both published
biconditionals follow without any further change to their assumptions. -/
theorem full_of_selector_implies_propagation
    (hrev : ∀ (n m : ℕ) (I : Instance n m),
      selectorFeasible I → propagationContradiction I) : FullStatement := by
  intro n m I
  have hforward := propagation_implies_selector I
  have hback := hrev n m I
  have hclosed := propagation_iff_all_closed I
  exact ⟨⟨hforward, hback⟩, ⟨fun h => hclosed.mp (hback h), fun h => hforward (hclosed.mpr h)⟩⟩

end AffineSelectorPropagation


theorem solution : AffineSelectorPropagation.FullStatement := by
  apply AffineSelectorPropagation.full_of_selector_implies_propagation
  intro n m I hsel
  exact AffineSelectorPropagation.selectorFeasible_implies_propagationContradiction I hsel
