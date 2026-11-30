-- Prove2me | Theorems.hex_31.hex_42.Thm_Formalism_MainNotions_IntegralHeckeForms_ExpDat_all_data_admT4
-- name    : Formalism.MainNotions.IntegralHeckeForms.ExpDat.all_data_admT4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:10.67+00:00
-- url     : https://prove2.me/theorems/31426f6b-ea86-5082-805e-c6092ff4ed53
-- title:
--   Exp Dat: all data adm T4
-- statement:
--   The Exp Dat construction uses the all data adm T4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L44-L51

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
variable (Y)

theorem Formalism.MainNotions.IntegralHeckeForms.ExpDat.all_data_admT4 : admT4 Y (ExpDat.all Y) := by sorry
