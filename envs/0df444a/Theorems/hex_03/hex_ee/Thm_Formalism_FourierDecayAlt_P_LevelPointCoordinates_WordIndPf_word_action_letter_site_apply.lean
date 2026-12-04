-- Prove2me | Theorems.hex_03.hex_ee.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_word_action_letter_site_apply
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.word_action_letter_site_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:59.386429+00:00
-- url     : https://prove2.me/theorems/03ee258b-dec3-58c6-b6a7-e4ddb9165daf
-- title:
--   Word Ind Pf: word action letter site apply
-- statement:
--   The Word Ind Pf construction uses the word action letter site apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L153-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L153-L165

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.word_action_letter_site_apply (κ : ℂ) (l : Wd.Letter ℂ S) (y : Wd.Ix S → V1 E) (e : Wd.Ix S) {τ : ℂ} (hτ : τ ≠ 0) :
    (act1 (Wd.vlet (site1 κ) l) y e).1 τ = rawA κ l (fun b => (y b).1) e τ := by sorry
