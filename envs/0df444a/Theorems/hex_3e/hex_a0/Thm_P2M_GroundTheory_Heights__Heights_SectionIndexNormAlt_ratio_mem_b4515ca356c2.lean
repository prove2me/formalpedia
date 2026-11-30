-- Prove2me | Theorems.hex_3e.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_ratio_mem_b4515ca356c2
-- name    : P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_ratio_mem_b4515ca356c2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:50.922286+00:00
-- url     : https://prove2.me/theorems/3ea08a92-96c2-5f1f-9048-048c1474ce74
-- title:
--   P2 M Ground Theory Heights  Heights Section Index Norm Alt ratio mem b4515ca356c2: P2 M Ground Theory Heights  Heights Section Index Norm Alt ratio mem b4515ca356c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Index Norm Alt ratio mem b4515ca356c2 construction uses the P2 M Ground Theory Heights  Heights Section Index Norm Alt ratio mem b4515ca356c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L20-L22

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

theorem P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_ratio_mem_b4515ca356c2 (p : Σ _ : Unit, T) (t : T) :
    y p / y ⟨(), t⟩ ∈ chartRingZ y (fun _ => t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionIndexNormAlt».«ratio_mem» := P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_ratio_mem_b4515ca356c2
