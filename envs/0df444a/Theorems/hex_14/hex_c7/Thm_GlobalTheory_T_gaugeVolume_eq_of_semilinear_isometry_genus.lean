-- Prove2me | Theorems.hex_14.hex_c7.Thm_GlobalTheory_T_gaugeVolume_eq_of_semilinear_isometry_genus
-- name    : GlobalTheory.T.gaugeVolume_eq_of_semilinear_isometry_genus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:19:24.663374+00:00
-- url     : https://prove2.me/theorems/14c7c676-9bc5-53a4-9661-90cbaa00012b
-- title:
--   T: gauge Volume eq of semilinear isometry genus
-- statement:
--   The T construction uses the gauge Volume eq of semilinear isometry genus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenusStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenusStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenusStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaugeVolume_eq_of_semilinear_isometry_genus : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), (∀ y, e (star y) = star (e y)) → I'.n = I.n → Aᴴ * I.J * A = I'.J.map e → (∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) → ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure], IsGaugeAll I c → IsGaugeAll I' c' → gaugeVol I c μf = gaugeVol I' c' μf' := by sorry
