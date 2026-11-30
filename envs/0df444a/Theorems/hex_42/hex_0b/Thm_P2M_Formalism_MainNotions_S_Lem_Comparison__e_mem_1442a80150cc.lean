-- Prove2me | Theorems.hex_42.hex_0b.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc
-- name    : P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:09:11.492684+00:00
-- url     : https://prove2.me/theorems/420b8f2f-b761-42eb-9fdb-4ccd271ff8dd
-- title:
--   P2 M Formalism Main Notions S Lem Comparison  e mem 1442a80150cc: P2 M Formalism Main Notions S Lem Comparison  e mem 1442a80150cc
-- statement:
--   The P2 M Formalism Main Notions S Lem Comparison  e mem 1442a80150cc construction uses the P2 M Formalism Main Notions S Lem Comparison  e mem 1442a80150cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AutLzFiniteOfLoop.lean#L34-L37

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lem Formalism.MainNotions.S.Lem.Comparison₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc {T : E} (F : LFlag S r T) (a : Fin r) : F.fl.e a ∈ Xflag F (a.val + 1) := by sorry

alias «Formalism».«MainNotions».«S».«Lem».«Comparison₂».«e_mem» := P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc
