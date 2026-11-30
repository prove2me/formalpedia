-- Prove2me | Theorems.hex_43.hex_d4.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admDZ_of_tied_labels
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.admDZ_of_tied_labels
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:48.605834+00:00
-- url     : https://prove2.me/theorems/43d4f5ac-a084-5110-8d5e-718c4eb6df2b
-- title:
--   RT: adm DZ of tied labels
-- statement:
--   The RT construction uses the adm DZ of tied labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L442-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L442-L455

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
variable {D : D7}

theorem Formalism.MainNotions.PairedCharacterCondition.RT.admDZ_of_tied_labels (P : Pend D) (hT : LzCompatibility P) (h : AdmDepthZeroTypes (D := D)) :
    admDZ P := by sorry
