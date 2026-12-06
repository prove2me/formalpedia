-- Prove2me | solution 2 for GroundTheory.Automorphic.GJStandardL.isUnit_infiniteAdeleRing_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:40.581507+00:00
-- url     : https://prove2.me/submissions/41a52245-aa08-4c5e-9bf9-748b7973a36a

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology Metric IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {x : InfiniteAdeleRing K} :
    IsUnit x ↔ ∀ w : InfinitePlace K, x w ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ w hw
    have h := congrFun u.mul_inv w
    change (u : InfiniteAdeleRing K) w * (↑u⁻¹ : InfiniteAdeleRing K) w = 1 at h
    rw [hw, zero_mul] at h
    exact zero_ne_one h
  · intro h
    refine ⟨⟨x, fun w ↦ (x w)⁻¹, ?_, ?_⟩, rfl⟩
    · funext w
      exact mul_inv_cancel₀ (h w)
    · funext w
      exact inv_mul_cancel₀ (h w)
end GroundTheory.Automorphic.GJStandardL
