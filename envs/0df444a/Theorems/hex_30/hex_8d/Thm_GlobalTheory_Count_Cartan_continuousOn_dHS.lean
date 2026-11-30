-- Prove2me | Theorems.hex_30.hex_8d.Thm_GlobalTheory_Count_Cartan_continuousOn_dHS
-- name    : GlobalTheory.Count.Cartan.continuousOn_dHS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:35:18.947568+00:00
-- url     : https://prove2.me/theorems/308dd225-f044-5811-bc3c-cd2ba3ba72ee
-- title:
--   Cartan: continuous On d HS
-- statement:
--   The Cartan construction uses the continuous On d HS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L359-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L359-L366

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem GlobalTheory.Count.Cartan.continuousOn_dHS (ε : Fin n → Bool) : ContinuousOn (dHS (n := n)) {g | inUJ ε g} := by sorry
