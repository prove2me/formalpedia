-- Prove2me | Theorems.hex_0e.hex_18.Thm_ModelDimension_ChowFactor_eval_eq_zero_of_common_zero
-- name    : ModelDimension.ChowFactor.eval_eq_zero_of_common_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:57:46.667483+00:00
-- url     : https://prove2.me/theorems/0e18aa0a-5748-5573-bc98-47dafaed6d63
-- title:
--   Chow Factor: eval eq zero of common zero
-- statement:
--   The Chow Factor construction uses the eval eq zero of common zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L191-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L191-L208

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
variable {e : ℕ}

theorem ModelDimension.ChowFactor.eval_eq_zero_of_common_zero {W : Ideal (MvPolynomial (Fin n) ℂ)}
    {g : MvPolynomial (Fin (e + 1) × Fin n) ℂ} (hg : IsChowForm W (e + 1) g)
    {w : Fin (e + 1) × Fin n → ℂ} {x : Fin n → ℂ} (hx : x ≠ 0) (hW : ∀ q ∈ W, eval x q = 0)
    (hw : ∀ i, ∑ j, w (i, j) * x j = 0) : eval w g = 0 := by sorry
