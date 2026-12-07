-- Prove2me | solution 2 for GlobalTheory.FrechetOpenMapping.exists_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:16:07.992976+00:00
-- url     : https://prove2.me/submissions/73fd37a8-d7ac-43b4-b0ae-7403d6ee5bb2

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
import Theorems.hex_08.hex_2a.Thm_GlobalTheory_FrechetOpenMapping_image_mem_nhds
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Pointwise
open GlobalTheory
open GlobalTheory.FrechetOpenMapping
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
namespace GlobalTheory.FrechetOpenMapping
theorem _root_.solution [CompleteSpace E] [(𝓝 (0 : E)).IsCountablyGenerated] [T2Space F]
    [BaireSpace F] (T : E →L[ℂ] F) (hT : Function.Bijective T) :
    ∃ S : F →L[ℂ] E, ∀ f, T (S f) = f := by
  let e := LinearEquiv.ofBijective (T : E →ₗ[ℂ] F) hT
  have hc : Continuous e.symm := by
    refine continuous_of_continuousAt_zero e.symm ?_
    rw [ContinuousAt, map_zero]
    intro U hU
    rw [mem_map]
    refine mem_of_superset (image_mem_nhds T hT.2 hU) ?_
    rintro _ ⟨x, hx, rfl⟩
    show e.symm (e x) ∈ U
    rw [e.symm_apply_apply]
    exact hx
  exact ⟨⟨e.symm.toLinearMap, hc⟩, fun f => e.apply_symm_apply f⟩
end GlobalTheory.FrechetOpenMapping
