-- Prove2me | Theorems.hex_08.hex_2a.Thm_GlobalTheory_FrechetOpenMapping_image_mem_nhds
-- name    : GlobalTheory.FrechetOpenMapping.image_mem_nhds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:29.533708+00:00
-- url     : https://prove2.me/theorems/082aa4f8-d43a-5e49-9df5-92fcb5f69b33
-- title:
--   Frechet Open Mapping: image mem nhds
-- statement:
--   The Frechet Open Mapping construction uses the image mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L95-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBijectionRightInverse.lean#L95-L186

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBijectionRightInverse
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

theorem GlobalTheory.FrechetOpenMapping.image_mem_nhds [CompleteSpace E] [(𝓝 (0 : E)).IsCountablyGenerated] [T2Space F] [BaireSpace F]
    (T : E →L[ℂ] F) (hT : Function.Surjective T) {U₀ : Set E} (h : U₀ ∈ 𝓝 (0 : E)) :
    T '' U₀ ∈ 𝓝 (0 : F) := by sorry
