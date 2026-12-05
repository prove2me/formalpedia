-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.isUnit_infiniteAdeleRing_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:23:51.939965+00:00
-- url     : https://prove2.me/submissions/81b371b4-2c35-4da7-ba11-070b114ec420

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
theorem solution {x : InfiniteAdeleRing K} :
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
