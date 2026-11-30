-- Prove2me | solution 1 for GlobalTheory.setLIntegral_subgroup_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:16.365896+00:00
-- url     : https://prove2.me/submissions/7e815301-2805-4b87-ad31-f73cabb4f49c

import Mathlib
import Definitions.hex_06.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralEqZeroOfStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MulAction
open scoped Pointwise ENNReal
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
namespace GlobalTheory
theorem _root_.solution (ν : Measure G) [ν.IsMulLeftInvariant] {Λ : Subgroup G}
    (c : Λ) (f : G → ℝ≥0∞) (s : Set G) :
    ∫⁻ g in s, f ((c : G) * g) ∂ν = ∫⁻ g in c • s, f g ∂ν := by
  have hpre : (fun g : G => (c : G) * g) ⁻¹' (c • s) = s := by
    ext g
    simp [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def]
  have h := (measurePreserving_mul_left ν (c : G)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_mulLeft (c : G)) f (c • s)
  rwa [hpre] at h
end GlobalTheory
