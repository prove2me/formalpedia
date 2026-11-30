-- Prove2me | solution 1 for PvsNP.product_exists_many_external_directions
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:25:34.189194+00:00
-- url     : https://prove2.me/submissions/be1ccaaa-46d5-4ea4-99a4-538b6b5b68b4

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNPProductLemma

/-- A coordinate is active inside a set if one can change just that
coordinate and stay inside the set. Several replacement values at one
coordinate still count only once. -/
def productCoordinateActive {n : ℕ} {Alphabet : Fin n → Type}
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) (i : Fin n) : Prop :=
  ∃ value : Alphabet i, value ≠ x i ∧ Function.update x i value ∈ vertices

instance {n : ℕ} {Alphabet : Fin n → Type}
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) (i : Fin n) :
    Decidable (productCoordinateActive vertices x i) := by
  unfold productCoordinateActive
  infer_instance

def productActiveDegree {n : ℕ} {Alphabet : Fin n → Type}
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) : ℕ :=
  (Finset.univ.filter fun i => productCoordinateActive vertices x i).card

section Slices

variable {n : ℕ} {Alphabet : Fin (n + 1) → Type}
variable [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]

private def productSlice (vertices : Finset (∀ i, Alphabet i)) (head : Alphabet 0) :
    Finset (∀ i : Fin n, Alphabet i.succ) :=
  Finset.univ.filter fun tail => Fin.cons head tail ∈ vertices

private theorem mem_productSlice (vertices : Finset (∀ i, Alphabet i)) (head : Alphabet 0)
    (tail : ∀ i : Fin n, Alphabet i.succ) :
    tail ∈ productSlice vertices head ↔ Fin.cons head tail ∈ vertices := by
  simp [productSlice]

omit [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)] in
private theorem update_cons_succ (head : Alphabet 0) (tail : ∀ i : Fin n, Alphabet i.succ)
    (i : Fin n) (value : Alphabet i.succ) :
    Function.update (Fin.cons head tail) i.succ value =
      Fin.cons head (Function.update tail i value) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases same : j = i
    · subst j
      simp [Fin.cons_succ]
    · simp [Fin.cons_succ, Function.update_of_ne, same]

private theorem productSlice_card_le (vertices : Finset (∀ i, Alphabet i)) (head : Alphabet 0) :
    (productSlice vertices head).card ≤ vertices.card := by
  let put : (∀ i : Fin n, Alphabet i.succ) → (∀ i, Alphabet i) := Fin.cons head
  have injective : Function.Injective put := Fin.cons_right_injective head
  rw [← Finset.card_image_of_injective (productSlice vertices head) injective]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨tail, present, rfl⟩ := Finset.mem_image.mp hx
  exact (mem_productSlice vertices head tail).mp present

end Slices

/-- Values at a coordinate that enter the set while all other coordinates stay fixed. -/
def productCoordinateFiber {n : ℕ} {Alphabet : Fin n → Type}
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) (i : Fin n) :
    Finset (Alphabet i) :=
  Finset.univ.filter fun value => Function.update x i value ∈ vertices

/-- The number of coordinates with at least the indicated fiber size. -/
def productRichDegree {n : ℕ} {Alphabet : Fin n → Type}
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) (width : ℕ) : ℕ :=
  (Finset.univ.filter fun i => width ≤ (productCoordinateFiber vertices x i).card).card

section RichSlices

variable {n : ℕ} {Alphabet : Fin (n + 1) → Type}
variable [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]

private theorem productCoordinateFiber_cons_succ (vertices : Finset (∀ i, Alphabet i))
    (head : Alphabet 0) (tail : ∀ i : Fin n, Alphabet i.succ) (i : Fin n) :
    productCoordinateFiber vertices (Fin.cons head tail) i.succ =
      productCoordinateFiber (productSlice vertices head) tail i := by
  ext value
  simp only [productCoordinateFiber, Finset.mem_filter, Finset.mem_univ, true_and,
    update_cons_succ, mem_productSlice]

private theorem productRichDegree_cons (vertices : Finset (∀ i, Alphabet i))
    (head : Alphabet 0) (tail : ∀ i : Fin n, Alphabet i.succ) (width : ℕ) :
    productRichDegree vertices (Fin.cons head tail) width =
      productRichDegree (productSlice vertices head) tail width +
      (if width ≤ (productCoordinateFiber vertices (Fin.cons head tail) 0).card then 1 else 0) := by
  unfold productRichDegree
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_succ, add_comm]
  simp only [productCoordinateFiber_cons_succ]

private def populatedHeads (vertices : Finset (∀ i, Alphabet i)) : Finset (Alphabet 0) :=
  Finset.univ.filter fun head => (productSlice vertices head).Nonempty

private theorem productCoordinateFiber_zero_le (vertices : Finset (∀ i, Alphabet i))
    (head : Alphabet 0) (tail : ∀ i : Fin n, Alphabet i.succ) :
    (productCoordinateFiber vertices (Fin.cons head tail) 0).card ≤ (populatedHeads vertices).card := by
  apply Finset.card_le_card
  intro value mem
  have inSet := (Finset.mem_filter.mp mem).2
  simp only [Fin.update_cons_zero] at inSet
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨tail, (mem_productSlice vertices value tail).mpr inSet⟩⟩

private theorem sum_populated_slices_le (vertices : Finset (∀ i, Alphabet i)) :
    (∑ head ∈ populatedHeads vertices, (productSlice vertices head).card) ≤ vertices.card := by
  classical
  let put (data : Sigma fun _ : Alphabet 0 => ∀ i : Fin n, Alphabet i.succ) :
      (∀ i, Alphabet i) := Fin.cons data.1 data.2
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn put
  · rintro ⟨head, tail⟩ member
    exact (mem_productSlice vertices head tail).mp (Finset.mem_sigma.mp member).2
  · rintro ⟨head, tail⟩ _ ⟨head', tail'⟩ _ same
    change Fin.cons head tail = Fin.cons head' tail' at same
    have sameHead : head = head' := by
      simpa only [Fin.cons_zero] using congrFun same 0
    subst head'
    exact congrArg (Sigma.mk head) (Fin.cons_right_injective head same)

end RichSlices

/-- If every point of a nonempty set has at least d coordinates with at
least width admissible values, the set has at least width^d points. -/
theorem product_card_lower_of_min_rich_degree (n d width : ℕ) (Alphabet : Fin n → Type)
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (nonempty : vertices.Nonempty)
    (minimum : ∀ x ∈ vertices, d ≤ productRichDegree vertices x width) :
    width ^ d ≤ vertices.card := by
  classical
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty
    have zeroDegree : d = 0 := by
      have count := minimum x hx
      simpa [productRichDegree] using count
    simpa [zeroDegree] using Finset.card_pos.mpr (show vertices.Nonempty from ⟨x, hx⟩)
  | succ n ih =>
    by_cases few : (populatedHeads vertices).card < width
    · obtain ⟨x, hx⟩ := nonempty
      have live : (productSlice vertices (x 0)).Nonempty :=
        ⟨Fin.tail x, (mem_productSlice vertices (x 0) _).mpr (by simpa using hx)⟩
      apply le_trans _ (productSlice_card_le vertices (x 0))
      apply ih d (fun i => Alphabet i.succ) _ live
      intro tail present
      have count := minimum (Fin.cons (x 0) tail) ((mem_productSlice vertices (x 0) tail).mp present)
      have short := (productCoordinateFiber_zero_le vertices (x 0) tail).trans_lt few
      simpa [productRichDegree_cons, not_le_of_gt short] using count
    · cases d with
      | zero => simpa using Finset.card_pos.mpr nonempty
      | succ d =>
        have small (head : Alphabet 0) (live : head ∈ populatedHeads vertices) :
            width ^ d ≤ (productSlice vertices head).card := by
          apply ih d (fun i => Alphabet i.succ) _ (Finset.mem_filter.mp live).2
          intro tail present
          have count := minimum (Fin.cons head tail) ((mem_productSlice vertices head tail).mp present)
          rw [productRichDegree_cons] at count
          split at count <;> omega
        calc
          width ^ (d + 1) = width * width ^ d := pow_succ' _ _
          _ ≤ (populatedHeads vertices).card * width ^ d :=
            Nat.mul_le_mul_right _ (le_of_not_gt few)
          _ = ∑ _ ∈ populatedHeads vertices, width ^ d := by simp
          _ ≤ ∑ head ∈ populatedHeads vertices, (productSlice vertices head).card :=
            Finset.sum_le_sum small
          _ ≤ vertices.card := sum_populated_slices_le vertices

private theorem productCoordinateActive_iff_two_le_fiber {n : ℕ}
    {Alphabet : Fin n → Type} [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (x : ∀ i, Alphabet i) (hx : x ∈ vertices)
    (i : Fin n) :
    productCoordinateActive vertices x i ↔ 2 ≤ (productCoordinateFiber vertices x i).card := by
  have baseline : x i ∈ productCoordinateFiber vertices x i := by
    simp [productCoordinateFiber, hx]
  change _ ↔ 1 < _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨value, different, legal⟩
    have member : value ∈ productCoordinateFiber vertices x i := by
      simp [productCoordinateFiber, legal]
    exact ⟨value, member, x i, baseline, different⟩
  · rintro ⟨first, firstIn, second, secondIn, different⟩
    by_cases firstDifferent : first ≠ x i
    · exact ⟨first, firstDifferent, (Finset.mem_filter.mp firstIn).2⟩
    · exact ⟨second, by simpa [not_ne_iff.mp firstDifferent] using different.symm,
        (Finset.mem_filter.mp secondIn).2⟩

/-- Simon's minimum-active-coordinate bound for a product of finite,
possibly different alphabets. -/
theorem product_card_lower_of_min_active_degree (n d : ℕ) (Alphabet : Fin n → Type)
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (vertices : Finset (∀ i, Alphabet i)) (nonempty : vertices.Nonempty)
    (minimum : ∀ x ∈ vertices, d ≤ productActiveDegree vertices x) :
    2 ^ d ≤ vertices.card := by
  apply product_card_lower_of_min_rich_degree n d 2 Alphabet vertices nonempty
  intro x hx
  simpa only [productActiveDegree, productRichDegree,
    productCoordinateActive_iff_two_le_fiber vertices x hx] using minimum x hx

/-- If every one-coordinate fiber of an ambient set has at least `width`
points, some point of any nonempty subset has a neighbor in the difference
in at least `n - Nat.log width inside.card` coordinate directions. -/
theorem product_exists_many_external_directions (n width : ℕ) (Alphabet : Fin n → Type)
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (inside ambient : Finset (∀ i, Alphabet i)) (nonempty : inside.Nonempty)
    (widthLower : 1 < width)
    (largeFibers : ∀ x ∈ inside, ∀ i, width ≤ (productCoordinateFiber ambient x i).card) :
    ∃ x ∈ inside, n - Nat.log width inside.card ≤
      (Finset.univ.filter fun i => productCoordinateActive (ambient \ inside) x i).card := by
  have lowDegree : ∃ x ∈ inside, productRichDegree inside x width ≤ Nat.log width inside.card := by
    by_contra! allHigh
    have lower := product_card_lower_of_min_rich_degree n (Nat.log width inside.card + 1)
      width Alphabet inside nonempty (fun x hx => Nat.succ_le_of_lt (allHigh x hx))
    exact (not_le_of_gt (Nat.lt_pow_succ_log_self widthLower inside.card)) lower
  obtain ⟨x, hx, low⟩ := lowDegree
  refine ⟨x, hx, ?_⟩
  have total := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => width ≤ (productCoordinateFiber inside x i).card)
  simp only [Finset.card_univ, Fintype.card_fin] at total
  unfold productRichDegree at low
  apply le_trans _ (Finset.card_le_card (s := Finset.univ.filter
    fun i => ¬width ≤ (productCoordinateFiber inside x i).card) ?_)
  · omega
  intro i hi
  have short := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
  have grows : (productCoordinateFiber inside x i).card < (productCoordinateFiber ambient x i).card :=
    short.trans_le (largeFibers x hx i)
  have replacement : ∃ value ∈ productCoordinateFiber ambient x i,
      value ∉ productCoordinateFiber inside x i := by
    by_contra! allInside
    exact (not_le_of_gt grows) (Finset.card_le_card allInside)
  obtain ⟨value, legal, outside⟩ := replacement
  have different : value ≠ x i := by
    rintro rfl
    exact outside (by simp [productCoordinateFiber, hx])
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, value, different, Finset.mem_sdiff.mpr
    ⟨(Finset.mem_filter.mp legal).2, fun yes => outside
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, yes⟩)⟩⟩

end PvsNPProductLemma

theorem solution (n width : ℕ) (Alphabet : Fin n → Type)
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (inside ambient : Finset (∀ i, Alphabet i)) (nonempty : inside.Nonempty)
    (widthLower : 1 < width)
    (largeFibers : ∀ x ∈ inside, ∀ i : Fin n,
      width ≤ (Finset.univ.filter fun value : Alphabet i =>
        Function.update x i value ∈ ambient).card) :
    ∃ x ∈ inside, n - Nat.log width inside.card ≤
      (Finset.univ.filter fun i : Fin n => ∃ value : Alphabet i,
        value ≠ x i ∧ Function.update x i value ∈ ambient \ inside).card := by
  classical
  exact PvsNPProductLemma.product_exists_many_external_directions n width Alphabet inside ambient
    nonempty widthLower largeFibers
