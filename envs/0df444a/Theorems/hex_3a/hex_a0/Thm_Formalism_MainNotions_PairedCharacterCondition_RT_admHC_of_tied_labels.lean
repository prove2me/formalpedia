-- Prove2me | Theorems.hex_3a.hex_a0.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_admHC_of_tied_labels
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.admHC_of_tied_labels
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:49.21486+00:00
-- url     : https://prove2.me/theorems/3aa0b9f7-0949-5b8f-aefd-5d8385df06cb
-- title:
--   RT: adm HC of tied labels
-- statement:
--   The RT construction uses the adm HC of tied labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L315-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L315-L319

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
open Formalism.IrreducibleCountingLemmas.TYPES
variable {D : D7}

theorem Formalism.MainNotions.PairedCharacterCondition.RT.admHC_of_tied_labels (P : Pend D) (hT : LzCompatibility P) (h : AdmHarishChandraTypes P) : HarishChandraLabels P := by sorry
