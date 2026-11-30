-- Prove2me | Theorems.hex_04.hex_03.Thm_Formalism_MainNotions_DIV_Inh_cLarge_iff
-- name    : Formalism.MainNotions.DIV.Inh.cLarge_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:55:43.413405+00:00
-- url     : https://prove2.me/theorems/0403c657-2b7a-4cf6-8ce3-4376d76ec295
-- title:
--   Inh: c Large iff
-- statement:
--   The Inh construction uses the c Large iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L85-L86

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.cLarge_iff (C6 Cd : ℝ) (K : Formalism.MainNotions.G.Consts) (ce : ErrC) :
    CLarge C6 Cd K ce ↔ 0 ≤ Cd ∧ C6 ≤ ce.c6 ∧ 3 * Cd ≤ 1 + K.dl1 ∧ 0 ≤ K.dl1 ∧ 0 ≤ K.dl2 ∧ 3 * Cd ≤ ce.dig := by sorry
