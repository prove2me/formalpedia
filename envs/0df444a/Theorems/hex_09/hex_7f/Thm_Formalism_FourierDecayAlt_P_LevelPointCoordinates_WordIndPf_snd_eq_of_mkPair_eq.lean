-- Prove2me | Theorems.hex_09.hex_7f.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_snd_eq_of_mkPair_eq
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.snd_eq_of_mkPair_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:06.411915+00:00
-- url     : https://prove2.me/theorems/097f0367-c86c-54cc-bc09-11f90337f9af
-- title:
--   Word Ind Pf: snd eq of mk Pair eq
-- statement:
--   The Word Ind Pf construction uses the snd eq of mk Pair eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordActionLetterSiteApply.lean#L91-L91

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.snd_eq_of_mkPair_eq (X Xs : Module.End ℂ V) : (Q.mkP X Xs).2.unop = Xs := by sorry
