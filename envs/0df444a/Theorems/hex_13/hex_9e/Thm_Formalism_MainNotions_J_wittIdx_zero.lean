-- Prove2me | Theorems.hex_13.hex_9e.Thm_Formalism_MainNotions_J_wittIdx_zero
-- name    : Formalism.MainNotions.J.wittIdx_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:11:36.486925+00:00
-- url     : https://prove2.me/theorems/139ebb10-1094-56f7-af3b-4781d12e63a9
-- title:
--   J: witt Idx zero
-- statement:
--   The J construction uses the witt Idx zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L95-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLw.lean#L95-L115

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.wittIdx_zero {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
    (h : ∀ x : S.V, x ≠ 0 → S.hT x x ≠ 0) : SchurIrreducible.wittIdx S = 0 := by sorry
