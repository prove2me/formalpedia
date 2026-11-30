-- Prove2me | Theorems.hex_2a.hex_7a.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_fourth_hypothesis_of_lifting
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.fourth_hypothesis_of_lifting
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:54.181433+00:00
-- url     : https://prove2.me/theorems/2a7ac512-dddf-5c43-8f65-55b7d0128122
-- title:
--   RT: fourth hypothesis of lifting
-- statement:
--   The RT construction uses the fourth hypothesis of lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L528-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L528-L531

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
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.PairedCharacterCondition.RT.fourth_hypothesis_of_lifting (D : D7) (hLP : LPMs D.nd D.naut) (h : AdmTypeTheory D.nd D.naut) : Formalism.MainNotions.SumRepresentations.ArchimedeanSignatureMatching D := by sorry
