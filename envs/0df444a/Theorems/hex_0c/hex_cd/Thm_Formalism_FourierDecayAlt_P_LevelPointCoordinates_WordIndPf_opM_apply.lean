-- Prove2me | Theorems.hex_0c.hex_cd.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_opM_apply
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.opM_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:37.964758+00:00
-- url     : https://prove2.me/theorems/0ccdd885-386a-592c-be47-ed2f89181490
-- title:
--   Word Ind Pf: op M apply
-- statement:
--   The Word Ind Pf construction uses the op M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L105-L106

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.opM_apply (m : ℂ → ℂ) (hm : ContDiffOn ℝ ∞ m {τ | τ ≠ 0}) (f : V1 E) (τ : ℂ) :
    (opM m hm f).1 τ = m τ • f.1 τ := by sorry
