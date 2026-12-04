-- Prove2me | Theorems.hex_40.hex_dd.Thm_UpperTheory_V_Cj_R_isRegInt_zero
-- name    : UpperTheory.V.Cj.R.isRegInt_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:13:44.673043+00:00
-- url     : https://prove2.me/theorems/40dd5341-7c43-5016-aa86-ef55370aaf2c
-- title:
--   R: is Reg Int zero
-- statement:
--   The R construction uses the is Reg Int zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/IsConjRepRefl.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/IsConjRepRefl.lean#L14-L14

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.R

theorem UpperTheory.V.Cj.R.isRegInt_zero : IsRegInt 0 0 := by sorry
