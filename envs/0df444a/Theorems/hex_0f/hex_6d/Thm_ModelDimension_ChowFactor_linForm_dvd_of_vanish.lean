-- Prove2me | Theorems.hex_0f.hex_6d.Thm_ModelDimension_ChowFactor_linForm_dvd_of_vanish
-- name    : ModelDimension.ChowFactor.linForm_dvd_of_vanish
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:03.833255+00:00
-- url     : https://prove2.me/theorems/0f6d513a-58e1-53c1-805c-43446300f417
-- title:
--   Chow Factor: lin Form dvd of vanish
-- statement:
--   The Chow Factor construction uses the lin Form dvd of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L80-L84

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

theorem ModelDimension.ChowFactor.linForm_dvd_of_vanish {x : Fin n → ℂ} (hx : x ≠ 0) {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ u : Fin n → ℂ, ∑ j, u j * x j = 0 → eval u p = 0) : linForm x ∣ p := by sorry
