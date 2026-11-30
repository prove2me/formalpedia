-- Prove2me | solution 1 for PvsNP.parallel_affine_boolean_fiber_card_lower
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:45:32.396217+00:00
-- url     : https://prove2.me/submissions/d71a5c3b-3c2a-4531-9190-fa5a6f8ca969

import Mathlib

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

namespace BooleanSupportProof.BooleanCoefficientProbe

variable {Index : Type} [DecidableEq Index]

/-- Evaluation of a squarefree Boolean monomial on an indicator assignment. -/
private def bit (vars point : Finset Index) : ZMod 2 :=
  if vars ⊆ point then 1 else 0

/-- Parity over the Boolean subcube supported by the probe selects the
same monomial and annihilates all others. -/
theorem monomial_probe (vars probe : Finset Index) :
    (∑ point ∈ probe.powerset, bit vars point) = if vars = probe then 1 else 0 := by
  classical
  unfold bit
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.Icc_eq_filter_powerset]
  by_cases subset : vars ⊆ probe
  · rw [Finset.card_Icc_finset subset]
    by_cases same : vars = probe
    · subst vars
      simp
    · have strict : vars.card < probe.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset, same⟩)
      have degree : 0 < probe.card - vars.card := Nat.sub_pos_of_lt strict
      simp only [if_neg same, Nat.cast_pow]
      rw [ZMod.natCast_self 2, zero_pow degree.ne']
  · have unequal : vars ≠ probe := fun eq => subset (eq ▸ Finset.Subset.rfl)
    have absent : Finset.Icc vars probe = ∅ := by
      ext point
      constructor
      · intro member
        obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp member
        exact False.elim (subset (lo.trans hi))
      · intro member
        simp at member
    rw [absent, Finset.card_empty, Nat.cast_zero, if_neg unequal]

/-- Coefficient extraction from evaluations on all subsets of the monomial
probe. Missing terms of a sparse expansion have coefficient zero. -/
theorem extract_coefficient (support : Finset (Finset Index))
    (coeff : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ point ∈ probe.powerset, ∑ vars ∈ support, coeff vars * bit vars point) =
      if probe ∈ support then coeff probe else 0 := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, monomial_probe, mul_ite, mul_one, mul_zero]
  simp

/-- In characteristic two the Boolean prefix-subset summation is its own
inverse. Thus the same parity formula reconstructs evaluation values from
the multilinear coefficient table and extracts that table from values. -/
theorem subset_sum_involution (f : Finset Index → ZMod 2) (probe : Finset Index) :
    (∑ middle ∈ probe.powerset, ∑ point ∈ middle.powerset, f point) = f probe := by
  classical
  have extend (middle : Finset Index) (inside : middle ∈ probe.powerset) :
      (∑ point ∈ middle.powerset, f point) =
        ∑ point ∈ probe.powerset, f point * bit point middle := by
    unfold bit
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext point
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun sub => ⟨sub.trans (Finset.mem_powerset.mp inside), sub⟩, And.right⟩
  rw [Finset.sum_congr rfl extend]
  simpa only [Finset.mem_powerset_self, if_pos] using
    extract_coefficient (probe.powerset) f probe

end BooleanSupportProof.BooleanCoefficientProbe

namespace BooleanSupportProof.SliceTopCoefficient

variable {Index : Type*} [DecidableEq Index]

/-- The coefficient indexed by a set with one newly inserted coordinate
is the sum of the coefficients of the two slices on the old set. -/
theorem subset_sum_insert {Value : Type*} [AddCommMonoid Value]
    (values : Finset Index → Value) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) :
    (∑ point ∈ (insert coordinate term).powerset, values point) =
      (∑ point ∈ term.powerset, values point) +
        ∑ point ∈ term.powerset, values (insert coordinate point) := by
  have separated : Disjoint term.powerset (term.powerset.image (insert coordinate)) := by
    rw [Finset.disjoint_left]
    intro point left right
    obtain ⟨prior, _, eq⟩ := Finset.mem_image.mp right
    have inPoint : coordinate ∈ point := eq ▸ Finset.mem_insert_self coordinate prior
    exact fresh (Finset.mem_powerset.mp left inPoint)
  rw [Finset.powerset_insert, Finset.sum_union separated, Finset.sum_image]
  intro first firstMem second secondMem equal
  have recover (point : Finset Index) (mem : point ∈ term.powerset) :
      (insert coordinate point).erase coordinate = point :=
    Finset.erase_insert (Finset.notMem_of_mem_powerset_of_notMem mem fresh)
  simpa only [recover first firstMem, recover second secondMem] using
    congrArg (fun point : Finset Index => point.erase coordinate) equal

/-- In characteristic two, the two slices of a degree-bounded
Boolean table agree on every coefficient at the degree limit. -/
theorem top_coefficients_agree_across_slices
    (values : Finset Index → ZMod 2) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) (degree : ℕ) (top : term.card = degree)
    (degreeBound : ∀ support : Finset Index, degree < support.card →
      (∑ point ∈ support.powerset, values point) = 0) :
    (∑ point ∈ term.powerset, values point) =
      ∑ point ∈ term.powerset, values (insert coordinate point) := by
  have larger : degree < (insert coordinate term).card := by
    rw [Finset.card_insert_of_notMem fresh, top]
    omega
  have zero := (subset_sum_insert values coordinate term fresh).symm.trans
    (degreeBound (insert coordinate term) larger)
  simpa only [ZMod.neg_eq_self_mod_two] using (eq_neg_iff_add_eq_zero.mpr zero)

end BooleanSupportProof.SliceTopCoefficient

namespace BooleanSupportProof

open scoped BigOperators

/-- The multilinear coefficient of a Boolean function, via subset parity. -/
def coefficient {I : Type} [DecidableEq I] (f : Finset I → ZMod 2)
    (term : Finset I) : ZMod 2 :=
  ∑ point ∈ term.powerset, f point

/-- Fixing any assignment outside a term of maximal possible degree leaves
    the coefficient of that term unchanged. -/
private theorem top_coefficient_on_slice {I : Type} [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card → coefficient f term = 0)
    (outside : Finset I) :
    ∀ term, Disjoint outside term → degree ≤ term.card →
      (∑ point ∈ term.powerset, f (outside ∪ point)) = coefficient f term := by
  induction outside using Finset.induction_on with
  | empty =>
    intro term _ _
    simp [coefficient]
  | @insert coordinate rest fresh ih =>
    intro term apart large
    have freshTerm : coordinate ∉ term :=
      fun member => Finset.disjoint_left.mp apart (Finset.mem_insert_self coordinate rest) member
    have restTerm : Disjoint rest term := apart.mono_left (Finset.subset_insert _ _)
    have restLarger : Disjoint rest (insert coordinate term) := by
      rw [Finset.disjoint_left]
      intro index inRest inLarger
      rcases Finset.mem_insert.mp inLarger with h | h
      · exact fresh (h ▸ inRest)
      · exact Finset.disjoint_left.mp restTerm inRest h
    have strictlyLarger : degree < (insert coordinate term).card := by
      rw [Finset.card_insert_of_notMem freshTerm]
      exact Nat.lt_succ_of_le large
    have vanishes : (∑ point ∈ (insert coordinate term).powerset, f (rest ∪ point)) = 0 :=
      (ih (insert coordinate term) restLarger strictlyLarger.le).trans
        (degreeBound (insert coordinate term) strictlyLarger)
    rw [SliceTopCoefficient.subset_sum_insert _ _ _ freshTerm] at vanishes
    have slicesAgree :
        (∑ point ∈ term.powerset, f (rest ∪ point)) =
          ∑ point ∈ term.powerset, f (rest ∪ insert coordinate point) := by
      simpa only [ZMod.neg_eq_self_mod_two] using (eq_neg_iff_add_eq_zero.mpr vanishes)
    calc
      _ = ∑ point ∈ term.powerset, f (rest ∪ insert coordinate point) := by
        apply Finset.sum_congr rfl
        intro point _
        congr 1
        ext index
        simp
      _ = ∑ point ∈ term.powerset, f (rest ∪ point) := slicesAgree.symm
      _ = coefficient f term := ih term restTerm large

/-- The binary Reed–Muller minimum-weight bound, with degree stated by
    vanishing of the Boolean multilinear coefficients above the threshold. -/
theorem nonzero_support_card_lower {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → ZMod 2) (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card → coefficient f term = 0)
    (nonzero : ∃ point, f point ≠ 0) :
    2 ^ (Fintype.card I - degree) ≤
      (Finset.univ.filter fun point => f point ≠ 0).card := by
  classical
  let present := Finset.univ.filter fun term : Finset I => coefficient f term ≠ 0
  have presentNonempty : present.Nonempty := by
    obtain ⟨point, value⟩ := nonzero
    by_contra absent
    have vanishes : (∑ term ∈ point.powerset, coefficient f term) = 0 := by
      apply Finset.sum_eq_zero
      intro term _
      by_contra h
      exact absent ⟨term, by simp [present, h]⟩
    exact value ((BooleanCoefficientProbe.subset_sum_involution f point).symm.trans vanishes)
  obtain ⟨term, termPresent, maximal⟩ :=
    Finset.exists_max_image present Finset.card presentNonempty
  have termCoefficient : coefficient f term ≠ 0 := (Finset.mem_filter.mp termPresent).2
  have termLe : term.card ≤ degree := Nat.le_of_not_gt
    (fun greater => termCoefficient (degreeBound term greater))
  have topDegree : ∀ larger, term.card < larger.card → coefficient f larger = 0 := by
    intro larger greater
    by_contra h
    exact (Nat.not_le_of_gt greater) (maximal larger (by simp [present, h]))
  let outsideSets := (Finset.univ \ term).powerset
  have outsideApart {outside : Finset I} (here : outside ∈ outsideSets) :
      Disjoint outside term := by
    refine Finset.disjoint_left.mpr ?_
    intro index inOutside inTerm
    exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp here inOutside)).2 inTerm
  have each (outside : Finset I) (here : outside ∈ outsideSets) :
      ∃ inside ∈ term.powerset, f (outside ∪ inside) ≠ 0 := by
    by_contra missing
    have zeroSum : (∑ inside ∈ term.powerset, f (outside ∪ inside)) = 0 := by
      apply Finset.sum_eq_zero
      intro inside insideTerm
      by_contra nonzeroHere
      exact missing ⟨inside, insideTerm, nonzeroHere⟩
    exact termCoefficient ((top_coefficient_on_slice f term.card topDegree outside
      term (outsideApart here) le_rfl).symm.trans zeroSum)
  let pick (outside : Finset I) : Finset I :=
    if here : outside ∈ outsideSets then outside ∪ Classical.choose (each outside here) else ∅
  have recover {outside : Finset I} (here : outside ∈ outsideSets) :
      pick outside \ term = outside := by
    simp only [pick, dif_pos here]
    have insideTerm : Classical.choose (each outside here) ⊆ term :=
      Finset.mem_powerset.mp (Classical.choose_spec (each outside here)).1
    ext index
    simp only [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨?_, fun h => ⟨Or.inl h, Finset.disjoint_left.mp (outsideApart here) h⟩⟩
    rintro ⟨h | h, notInTerm⟩
    · exact h
    · exact False.elim (notInTerm (insideTerm h))
  have many : outsideSets.card ≤ (Finset.univ.filter fun point => f point ≠ 0).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro outside here
      have member : outside ∈ outsideSets := here
      have picked : pick outside = outside ∪ Classical.choose (each outside member) :=
        dif_pos member
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [picked]
      exact (Classical.choose_spec (each outside member)).2
    · intro left leftHere right rightHere equal
      rw [← recover leftHere, ← recover rightHere, equal]
  calc
    2 ^ (Fintype.card I - degree) ≤ 2 ^ (Fintype.card I - term.card) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left termLe _)
    _ = outsideSets.card := by
      simp [outsideSets, Finset.card_sdiff_of_subset (Finset.subset_univ term)]
    _ ≤ _ := many

/-- The same bound in the form used for a block of directions: a nonempty
    common fibre whose indicator has low degree contains many assignments. -/
theorem fiber_card_lower_of_indicator_degree {I : Type} [Fintype I] [DecidableEq I]
    (inFiber : Finset I → Prop) [DecidablePred inFiber] (degree : ℕ)
    (degreeBound : ∀ term, degree < term.card →
      coefficient (fun point => if inFiber point then 1 else 0) term = 0)
    (nonempty : ∃ point, inFiber point) :
    2 ^ (Fintype.card I - degree) ≤ (Finset.univ.filter inFiber).card := by
  obtain ⟨point, present⟩ := nonempty
  have nonzero : ∃ point, (if inFiber point then 1 else 0 : ZMod 2) ≠ 0 :=
    ⟨point, by simp [present]⟩
  simpa using nonzero_support_card_lower
    (fun point => if inFiber point then 1 else 0) degree degreeBound nonzero

end BooleanSupportProof

namespace AffineTranslationProof

variable {I J R : Type} [CommRing R]

private theorem affine_factor_degree (form : MvPolynomial J R) (offset : R)
    (degree : form.totalDegree ≤ 1) : (form + C offset).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le degree (by simp))

private theorem affine_product_degree (term : Finset I) (forms : I → MvPolynomial J R)
    (offset : I → R) (degree : ∀ i, (forms i).totalDegree ≤ 1) :
    (∏ i ∈ term, (forms i + C (offset i))).totalDegree ≤ term.card := by
  classical
  induction term using Finset.induction_on with
  | empty => simp
  | @insert i rest fresh ih =>
    rw [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    refine (totalDegree_mul _ _).trans ?_
    have factor := affine_factor_degree (forms i) (offset i) (degree i)
    omega

/-- Changing only the offsets in a product of affine-linear factors
    cancels its top degree. The zero polynomial has degree zero here. -/
private theorem affine_product_difference_degree (term : Finset I)
    (forms : I → MvPolynomial J R) (first second : I → R)
    (degree : ∀ i, (forms i).totalDegree ≤ 1) :
    ((∏ i ∈ term, (forms i + C (first i))) -
      (∏ i ∈ term, (forms i + C (second i)))).totalDegree ≤ term.card - 1 := by
  classical
  induction term using Finset.induction_on with
  | empty => simp
  | @insert i rest fresh ih =>
    let left := ∏ j ∈ rest, (forms j + C (first j))
    let right := ∏ j ∈ rest, (forms j + C (second j))
    have split :
        (forms i + C (first i)) * left - (forms i + C (second i)) * right =
          C (first i - second i) * left + (forms i + C (second i)) * (left - right) := by
      rw [map_sub]
      ring
    rw [Finset.prod_insert fresh, Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    change ((forms i + C (first i)) * left -
      (forms i + C (second i)) * right).totalDegree ≤ rest.card + 1 - 1
    rw [split, Nat.add_sub_cancel]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ ?_
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact affine_product_degree rest forms first degree
    · by_cases empty : rest = ∅
      · simp [left, right, empty]
      · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (affine_factor_degree _ _ (degree i)) ih).trans (by omega))

noncomputable def affineSubstitution (forms : I → MvPolynomial J R)
    (offset : I → R) : MvPolynomial I R →+* MvPolynomial J R :=
  eval₂Hom C (fun i => forms i + C (offset i))

theorem eval_affineSubstitution (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (offset : I → R) (point : J → R) :
    eval point (affineSubstitution forms offset p) =
      eval (fun i => eval point (forms i) + offset i) p := by
  change eval point (eval₂ C (fun i => forms i + C (offset i)) p) = _
  rw [← eval_assoc]
  simp [Function.comp_def]

/-- The degree drop also holds with repeated powers in the input polynomial. -/
theorem affineSubstitution_difference_totalDegree_le (p : MvPolynomial I R)
    (forms : I → MvPolynomial J R) (first second : I → R)
    (degree : ℕ) (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1) :
    (affineSubstitution forms first p - affineSubstitution forms second p).totalDegree ≤
      degree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply totalDegree_finsetSum_le
  intro exp member
  simp only [affineSubstitution, eval₂Hom_monomial, ← mul_sub]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  let factors := exp.support.sigma (fun i => Finset.range (exp i))
  have prod_eq (offset : I → R) :
      exp.prod (fun i e => (forms i + C (offset i)) ^ e) =
        ∏ a ∈ factors, (forms a.1 + C (offset a.1)) := by
    dsimp only [factors]
    rw [Finsupp.prod, Finset.prod_sigma]
    simp
  have factorsCard : factors.card = exp.sum (fun _ e => e) := by
    simp [factors, Finset.card_sigma, Finsupp.sum]
  rw [prod_eq first, prod_eq second]
  have top : factors.card ≤ degree + 1 :=
    factorsCard.trans_le ((le_totalDegree member).trans pDegree)
  exact (affine_product_difference_degree factors
    (fun a => forms a.1) (fun a => first a.1) (fun a => second a.1)
    (fun a => formsDegree a.1)).trans (by omega)

/-- Constancy on one affine cube lowers the degree of the normalized
    restriction to every parallel cube, even for an arbitrary input
    multivariate polynomial with repeated powers. -/
theorem exists_normalized_restriction_on_parallel_affine_cube
    (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (reference target : I → R) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1)
    (constant : R)
    (constancy : ∀ point : J → R,
      eval (fun i => eval point (forms i) + reference i) p = constant)
    (base : J → R) :
    ∃ q : MvPolynomial J R, q.totalDegree ≤ degree ∧
      ∀ point : J → R, eval point q =
        eval (fun i => eval point (forms i) + target i) p -
          eval (fun i => eval base (forms i) + target i) p := by
  let delta := affineSubstitution forms target p - affineSubstitution forms reference p
  let adjustment := constant - eval (fun i => eval base (forms i) + target i) p
  have deltaDegree : delta.totalDegree ≤ degree :=
    affineSubstitution_difference_totalDegree_le p forms target reference degree formsDegree pDegree
  refine ⟨delta + C adjustment, (totalDegree_add _ _).trans (max_le deltaDegree (by simp)), ?_⟩
  intro point
  simp only [eval_add, eval_C, delta, eval_sub, eval_affineSubstitution, constancy, adjustment]
  ring

end AffineTranslationProof

namespace BinaryPolynomialFiberProof

def booleanPoint {I : Type} [DecidableEq I] (point : Finset I) (i : I) : ZMod 2 :=
  if i ∈ point then 1 else 0

/-- Evaluating a polynomial on the Boolean cube preserves the upper bound
on its degree when Boolean coefficients are read by subset parity. -/
private theorem eval_subset_sum_zero {I : Type} [DecidableEq I]
    (p : MvPolynomial I (ZMod 2)) (degree : ℕ) (degreeBound : p.totalDegree ≤ degree)
    (term : Finset I) (large : degree < term.card) :
    (∑ point ∈ term.powerset, eval (booleanPoint point) p) = 0 := by
  conv_lhs => rw [p.as_sum]
  simp only [eval_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro ex present
  have exponentBound : ex.sum (fun _ e => e) ≤ degree :=
    (le_totalDegree present).trans degreeBound
  have coordinate : ∃ i ∈ term, ex i = 0 := by
    by_contra! positive
    have contained : term ⊆ ex.support := fun i mem => Finsupp.mem_support_iff.mpr (positive i mem)
    have count : term.card ≤ ∑ i ∈ term, ex i := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (positive i hi)
    have total : (∑ i ∈ term, ex i) ≤ ex.sum (fun _ e => e) :=
      Finset.sum_le_sum_of_subset contained
    exact (not_le_of_gt large) (count.trans (total.trans exponentBound))
  obtain ⟨i, mem, zero⟩ := coordinate
  rw [← Finset.insert_erase mem, BooleanSupportProof.SliceTopCoefficient.subset_sum_insert _ _ _
    (Finset.notMem_erase _ _)]
  have invariant (point : Finset I) :
      eval (booleanPoint (insert i point)) (monomial ex (coeff ex p)) =
      eval (booleanPoint point) (monomial ex (coeff ex p)) := by
    simp only [eval_monomial, Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have distinct : j ≠ i := fun equal => (Finsupp.mem_support_iff.mp hj) (equal ▸ zero)
    simp [booleanPoint, Finset.mem_insert, distinct]
  have doubleZero : ∀ value : ZMod 2, value + value = 0 := by decide
  simp only [invariant, doubleZero]

/-- A nonzero polynomial evaluation on the binary cube has support at
least two to the power of its dimension minus the polynomial degree. -/
theorem mvPolynomial_boolean_support_lower {I : Type} [Fintype I] [DecidableEq I]
    (p : MvPolynomial I (ZMod 2)) (degree : ℕ) (degreeBound : p.totalDegree ≤ degree)
    (nonzero : ∃ point, eval (booleanPoint point) p ≠ 0) :
    2 ^ (Fintype.card I - degree) ≤
      (Finset.univ.filter fun point => eval (booleanPoint point) p ≠ 0).card :=
  BooleanSupportProof.nonzero_support_card_lower (fun point => eval (booleanPoint point) p)
    degree (eval_subset_sum_zero p degree degreeBound) nonzero

/-- Over the binary field, every nonempty common fiber of polynomial
evaluations has cardinality at least two to the power of the degree deficit. -/
theorem mvPolynomial_boolean_fiber_card_lower {I Check : Type}
    [Fintype I] [DecidableEq I] [Fintype Check]
    (equation : Check → MvPolynomial I (ZMod 2)) (base : Finset I)
    (degree : ℕ) (degreeBound : (∑ check, (equation check).totalDegree) ≤ degree) :
    2 ^ (Fintype.card I - degree) ≤ (Finset.univ.filter fun point =>
      ∀ check, eval (booleanPoint point) (equation check) =
        eval (booleanPoint base) (equation check)).card := by
  classical
  let factor (check : Check) : MvPolynomial I (ZMod 2) :=
    1 + (equation check - C (eval (booleanPoint base) (equation check)))
  let indicator := ∏ check, factor check
  have factorDegree (check : Check) : (factor check).totalDegree ≤ (equation check).totalDegree := by
    unfold factor
    exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_sub_C_le _ _))
  have indicatorDegree : indicator.totalDegree ≤ degree :=
    (totalDegree_finsetProd _ factor).trans
      ((Finset.sum_le_sum fun check _ => factorDegree check).trans degreeBound)
  have binary : ∀ x y : ZMod 2, 1 + (x - y) ≠ 0 ↔ x = y := by decide
  have fiber_nonzero (point : Finset I) : eval (booleanPoint point) indicator ≠ 0 ↔
      ∀ check, eval (booleanPoint point) (equation check) =
        eval (booleanPoint base) (equation check) := by
    simp only [indicator, eval_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
      factor, eval_add, map_one, eval_sub, eval_C, binary]
  have witness : eval (booleanPoint base) indicator ≠ 0 := (fiber_nonzero base).mpr fun _ => rfl
  have lower := mvPolynomial_boolean_support_lower indicator degree indicatorDegree ⟨base, witness⟩
  refine lower.trans (Finset.card_le_card ?_)
  intro point support
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fiber_nonzero point).mp
    (Finset.mem_filter.mp support).2⟩

/-- A constant reference affine cube lowers the degree budget for all
common fibers on a parallel binary cube. -/
theorem parallel_affine_boolean_fiber_card_lower {I J Check : Type}
    [Fintype J] [DecidableEq J] [Fintype Check]
    (coordinate : Check → MvPolynomial I (ZMod 2))
    (forms : I → MvPolynomial J (ZMod 2))
    (reference target : I → ZMod 2) (base : Finset J)
    (bound : Check → ℕ) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (coordinateDegree : ∀ check, (coordinate check).totalDegree ≤ bound check + 1)
    (budget : (∑ check, bound check) ≤ degree)
    (constant : Check → ZMod 2)
    (constancy : ∀ check (point : J → ZMod 2),
      eval (fun i => eval point (forms i) + reference i) (coordinate check) = constant check) :
    2 ^ (Fintype.card J - degree) ≤ (Finset.univ.filter fun point => ∀ check,
      eval (fun i => eval (booleanPoint point) (forms i) + target i) (coordinate check) =
        eval (fun i => eval (booleanPoint base) (forms i) + target i) (coordinate check)).card := by
  classical
  have normalized (check : Check) :=
    AffineTranslationProof.exists_normalized_restriction_on_parallel_affine_cube
      (coordinate check) forms reference target (bound check) formsDegree (coordinateDegree check)
      (constant check) (constancy check) (booleanPoint base)
  choose witness witnessDegree witnessEval using normalized
  have witnessBudget : (∑ check, (witness check).totalDegree) ≤ degree :=
    (Finset.sum_le_sum (fun check _ => witnessDegree check)).trans budget
  have bounded := mvPolynomial_boolean_fiber_card_lower witness base degree witnessBudget
  refine bounded.trans (Finset.card_le_card ?_)
  intro point covered
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun check => ?_⟩
  have same := (Finset.mem_filter.mp covered).2 check
  rw [witnessEval check, witnessEval check, sub_self] at same
  exact sub_eq_zero.mp same

end BinaryPolynomialFiberProof

theorem solution {I J Check : Type}
    [Fintype J] [DecidableEq J] [Fintype Check]
    (coordinate : Check → MvPolynomial I (ZMod 2))
    (forms : I → MvPolynomial J (ZMod 2))
    (reference target : I → ZMod 2) (base : Finset J)
    (bound : Check → ℕ) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (coordinateDegree : ∀ check, (coordinate check).totalDegree ≤ bound check + 1)
    (budget : (∑ check, bound check) ≤ degree)
    (constant : Check → ZMod 2)
    (constancy : ∀ check (point : J → ZMod 2),
      eval (fun i => eval point (forms i) + reference i) (coordinate check) = constant check) :
    2 ^ (Fintype.card J - degree) ≤ (Finset.univ.filter fun point : Finset J => ∀ check,
      eval (fun i => eval (fun j => if j ∈ point then 1 else 0) (forms i) + target i) (coordinate check) =
        eval (fun i => eval (fun j => if j ∈ base then 1 else 0) (forms i) + target i) (coordinate check)).card := by
  exact BinaryPolynomialFiberProof.parallel_affine_boolean_fiber_card_lower coordinate forms
    reference target base bound degree formsDegree coordinateDegree budget constant constancy
