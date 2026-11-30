-- Prove2me | solution 1 for PvsNP.SliceTopCoefficient.top_coefficients_agree_across_slices
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T18:58:05.955741+00:00
-- url     : https://prove2.me/submissions/cb65bd24-a76f-4b32-bc07-c1ec8b174049

import Mathlib

namespace PvsNPSliceTopCoefficient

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

end PvsNPSliceTopCoefficient

theorem solution {Index : Type*} [DecidableEq Index]
    (values : Finset Index → ZMod 2) (coordinate : Index) (term : Finset Index)
    (fresh : coordinate ∉ term) (degree : ℕ) (top : term.card = degree)
    (degreeBound : ∀ support : Finset Index, degree < support.card →
      (∑ point ∈ support.powerset, values point) = 0) :
    (∑ point ∈ term.powerset, values point) =
      ∑ point ∈ term.powerset, values (insert coordinate point) := by
  exact PvsNPSliceTopCoefficient.top_coefficients_agree_across_slices values coordinate
    term fresh degree top degreeBound
