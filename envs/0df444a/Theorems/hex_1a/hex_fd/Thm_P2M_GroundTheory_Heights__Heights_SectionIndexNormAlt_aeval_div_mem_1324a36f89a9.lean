-- Prove2me | Theorems.hex_1a.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_aeval_div_mem_1324a36f89a9
-- name    : P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_aeval_div_mem_1324a36f89a9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:49.157794+00:00
-- url     : https://prove2.me/theorems/1afd2b40-30ee-59d5-ac69-e5f405c86118
-- title:
--   P2 M Ground Theory Heights  Heights Section Index Norm Alt aeval div mem 1324a36f89a9: P2 M Ground Theory Heights  Heights Section Index Norm Alt aeval div mem 1324a36f89a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Index Norm Alt aeval div mem 1324a36f89a9 construction uses the P2 M Ground Theory Heights  Heights Section Index Norm Alt aeval div mem 1324a36f89a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L42-L57

import Mathlib
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
import Definitions.hex_ae.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineIndex
import Definitions.hex_a5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLineDegree
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.SectionIndexNormAlt
variable {T : Type} {K' : Type} [Field K'] {y : (Σ _ : Unit, T) → K'}

theorem P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_aeval_div_mem_1324a36f89a9 [Fintype T] {s : MRing (fun _ : Unit => T)} (hs : IsMultiHomog s (fun _ => 1))
    (t : T) : aeval y s / y ⟨(), t⟩ ∈ chartRingZ y (fun _ => t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionIndexNormAlt».«aeval_div_mem» := P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_aeval_div_mem_1324a36f89a9
