-- Prove2me | Theorems.hex_15.hex_2b.Thm_ModelDimension_ChowFactor_eval_sectionPoly
-- name    : ModelDimension.ChowFactor.eval_sectionPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:01:38.912927+00:00
-- url     : https://prove2.me/theorems/152b85af-721b-52c9-a7d6-2535a385b4b0
-- title:
--   Chow Factor: eval section Poly
-- statement:
--   The Chow Factor construction uses the eval section Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L156-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/EvalEqZeroOfCommonZero.lean#L156-L166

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

theorem ModelDimension.ChowFactor.eval_sectionPoly (g : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (v : Fin e × Fin n → ℂ)
    (u : Fin n → ℂ) : eval u (sectionPoly g v) = eval (consGroup u v) g := by sorry
