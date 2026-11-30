-- Prove2me | Theorems.hex_1a.hex_b6.Thm_GlobalTheory_SUWt_dgm_split
-- name    : GlobalTheory.SUWt.dgm_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:30.621909+00:00
-- url     : https://prove2.me/theorems/1ab6151a-4f18-58de-8ecc-af2b6e588847
-- title:
--   SUWt: dgm split
-- statement:
--   The SUWt construction uses the dgm split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L45-L54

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

theorem GlobalTheory.SUWt.dgm_split (θ : Fin n → ℝ) (t : ℝ) :
    dgm θ = Complex.exp ((t : ℂ) * Complex.I) • dgm (fun a => θ a - t) := by sorry
