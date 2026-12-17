-- Prove2me | Theorems.hex_1b.hex_f6.Thm_ModelDimension_ChowFactor_eq_smul_of_linForm_dvd
-- name    : ModelDimension.ChowFactor.eq_smul_of_linForm_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:56:51.455766+00:00
-- url     : https://prove2.me/theorems/1bf6e85f-1a7a-559a-bdef-f575ff12a4b3
-- title:
--   Chow Factor: eq smul of lin Form dvd
-- statement:
--   The Chow Factor construction uses the eq smul of lin Form dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L105-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L105-L121

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}

theorem ModelDimension.ChowFactor.eq_smul_of_linForm_dvd {x y : Fin n → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : linForm x ∣ linForm y) : ∃ t : ℂ, y = t • x := by sorry
