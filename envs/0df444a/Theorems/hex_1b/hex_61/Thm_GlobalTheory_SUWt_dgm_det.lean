-- Prove2me | Theorems.hex_1b.hex_61.Thm_GlobalTheory_SUWt_dgm_det
-- name    : GlobalTheory.SUWt.dgm_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:27.325131+00:00
-- url     : https://prove2.me/theorems/1b61c7de-92f9-5abb-bb48-a1279246c614
-- title:
--   SUWt: dgm det
-- statement:
--   The SUWt construction uses the dgm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L39-L40

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}

theorem GlobalTheory.SUWt.dgm_det (θ : Fin n → ℝ) : (dgm θ).det = Complex.exp (((∑ a, θ a : ℝ) : ℂ) * Complex.I) := by sorry
