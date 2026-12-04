-- Prove2me | Theorems.hex_02.hex_13.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_oneBT_eq_raw
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.oneBT_eq_raw
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:45:17.890866+00:00
-- url     : https://prove2.me/theorems/0213fbd7-bce0-54cd-b662-d47b1ff3b2a3
-- title:
--   Word Ind Pf: one BT eq raw
-- statement:
--   The Word Ind Pf construction uses the one BT eq raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L167-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L167-L190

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.oneBT_eq_raw (κ : ℂ) (w : List (Wd.Letter ℂ S)) (x : Wd.Ix S → V1 E) :
    ∀ e, ∀ τ, τ ≠ 0 → (act1 (Wd.bT (site1 κ) w) x e).1 τ = rawBT κ w (fun b => (x b).1) e τ := by sorry
