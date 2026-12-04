-- Prove2me | Theorems.hex_34.hex_fb.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_rawBT_congr
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:50:27.219199+00:00
-- url     : https://prove2.me/theorems/34fb0656-c263-58f5-9878-fc5d4b636422
-- title:
--   Word Ind Pf: raw BT congr
-- statement:
--   The Word Ind Pf construction uses the raw BT congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L57-L64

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.rawBT_congr (κ : ℂ) (w : List (Wd.Letter ℂ S)) {x y : Wd.Ix S → ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ b, ∀ τ ∈ U, x b τ = y b τ) : ∀ e, ∀ τ ∈ U, rawBT κ w x e τ = rawBT κ w y e τ := by sorry
