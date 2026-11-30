-- Prove2me | Theorems.hex_25.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_v_l_pow
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.v_l_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:17:42.095398+00:00
-- url     : https://prove2.me/theorems/25bb58ae-c978-47f5-af6b-59c59396d79a
-- title:
--   Up FBr: v l pow
-- statement:
--   The Up FBr construction uses the v l pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L139-L141

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}

theorem Formalism.L2.FormalSeriesBounds.UpFBr.v_l_pow (n : ℕ) : V.v ((V.l : C) ^ n) = ((n : ℝ) : WithTop ℝ) := by sorry
