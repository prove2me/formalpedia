-- Prove2me | Theorems.hex_05.hex_53.Thm_GlobalTheory_Count_Cartan_hs_diag
-- name    : GlobalTheory.Count.Cartan.hs_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:19.644897+00:00
-- url     : https://prove2.me/theorems/05530150-8d00-561b-8f68-0371e0c873df
-- title:
--   Cartan: hs diag
-- statement:
--   The Cartan construction uses the hs diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L70-L85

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

theorem GlobalTheory.Count.Cartan.hs_diag {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (d : Fin n → ℝ) :
    hs (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) = ∑ i, d i ^ 2 := by sorry
