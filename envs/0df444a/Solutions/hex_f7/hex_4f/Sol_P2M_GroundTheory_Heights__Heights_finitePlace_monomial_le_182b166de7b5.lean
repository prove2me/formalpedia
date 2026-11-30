-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:36.603448+00:00
-- url     : https://prove2.me/submissions/aad69231-3d64-4301-813d-bc646d09c3f4

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
import Theorems.hex_a9.hex_92.Thm_P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (v : FinitePlace K) (y : Cone n K) {m : Coord n →₀ ℕ} {δ : ι → ℕ}
    (hm : Finsupp.weight (coordDeg n) m = δ) :
    v (∏ p ∈ m.support, y p.1 p.2 ^ m p) ≤ ∏ k, (⨆ i, v (y k i)) ^ δ k := by
  classical
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ p ∈ m.support, v (y p.1 p.2) ^ m p
      ≤ ∏ p ∈ m.support, (⨆ i, v (y p.1 i)) ^ m p := by
        refine Finset.prod_le_prod (fun p _ ↦ pow_nonneg (apply_nonneg v _) _) fun p _ ↦ ?_
        exact pow_le_pow_left₀ (apply_nonneg v _)
          (le_ciSup (f := fun i ↦ v (y p.1 i)) (Set.finite_range _).bddAbove p.2) _
    _ = ∏ p : Coord n, (⨆ i, v (y p.1 i)) ^ m p := by
        refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = ∏ k, (⨆ i, v (y k i)) ^ δ k := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        show ∏ i, (⨆ j, v (y k j)) ^ m ⟨k, i⟩ = _
        rw [Finset.prod_pow_eq_pow_sum, sum_block_exponents hm k]
end GroundTheory.Heights₂.Heights
