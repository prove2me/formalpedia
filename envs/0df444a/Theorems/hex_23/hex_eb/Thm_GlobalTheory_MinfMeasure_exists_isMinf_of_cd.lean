-- Prove2me | Theorems.hex_23.hex_eb.Thm_GlobalTheory_MinfMeasure_exists_isMinf_of_cd
-- name    : GlobalTheory.MinfMeasure.exists_isMinf_of_cd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:59:54.636438+00:00
-- url     : https://prove2.me/theorems/23ebe7ca-f6f5-45ed-aadc-a5c746667dd5
-- title:
--   Minf Measure: exists is Minf of cd
-- statement:
--   The Minf Measure construction uses the exists is Minf of cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsMinfOfDensity.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsMinfOfDensity.lean#L21-L24

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_ea.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMinfOfDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR MeasureTheory
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.MinfMeasure

theorem GlobalTheory.MinfMeasure.exists_isMinf_of_cd (h : Nonempty CDHaar) (p q : ℕ) : ∃ m : Measure (UpqT p q), Lev.IsMinf m := by sorry
