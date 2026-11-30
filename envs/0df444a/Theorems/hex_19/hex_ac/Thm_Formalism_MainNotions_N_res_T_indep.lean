-- Prove2me | Theorems.hex_19.hex_ac.Thm_Formalism_MainNotions_N_res_T_indep
-- name    : Formalism.MainNotions.N.res_T_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:31:02.801317+00:00
-- url     : https://prove2.me/theorems/19acd57c-c7fe-5eaf-89e4-d48cefefb8d8
-- title:
--   N: res T indep
-- statement:
--   The N construction uses the res T indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L29-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleRankR.lean#L29-L46

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.MainNotions.N.res_T_indep (D : D7) (a : D.nd.Loc) (f : D.nd.T a) (x x' : D.nd.X a) :
    IsLocalRing.residue (D.nd.O a) ((f : D.nd.X a → D.nd.O a) x) =
      IsLocalRing.residue (D.nd.O a) ((f : D.nd.X a → D.nd.O a) x') := by sorry
