-- Prove2me | solution 1 for GlobalTheory.exists_inv_integral_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:12:21.325356+00:00
-- url     : https://prove2.me/submissions/49af00d1-8564-4f39-917b-538958ecf82b

import Mathlib
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCosetTranslateMemOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {O K : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {ϖ : O}
    (hϖ : Irreducible ϖ) (y : K) (hy : ¬ ∃ c : O, y = algebraMap O K ϖ * algebraMap O K c) :
    ∃ u : O, algebraMap O K u * y = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy ⟨0, by simp⟩
  rcases ValuationRing.isInteger_or_isInteger O y with ⟨a, ha⟩ | ⟨u, hu⟩
  · have hau : IsUnit a := by
      by_contra hna
      have hmem : a ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal a).2 hna
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, rfl⟩ := hmem
      exact hy ⟨c, by rw [← ha, map_mul]⟩
    obtain ⟨v, rfl⟩ := hau
    refine ⟨(v⁻¹ : Oˣ), ?_⟩
    rw [← ha, ← map_mul]
    simp
  · exact ⟨u, by rw [hu]; exact inv_mul_cancel₀ hy0⟩
end GlobalTheory
