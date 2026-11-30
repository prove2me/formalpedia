-- Prove2me | Theorems.hex_1d.hex_da.Thm_Formalism_MainNotions_DIV_Inh_CLarge_of_explicit
-- name    : Formalism.MainNotions.DIV.Inh.CLarge_of_explicit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:32.248388+00:00
-- url     : https://prove2.me/theorems/1dda0726-0fcf-5fd5-ba12-7bf8ababb80f
-- title:
--   Inh: CLarge of explicit
-- statement:
--   The Inh construction uses the CLarge of explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L106-L107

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

theorem Formalism.MainNotions.DIV.Inh.CLarge_of_explicit (K : Formalism.MainNotions.G.Consts) (ce : ErrC) (h6 : ce.c6 = 12) (hd : ce.dig = 3) (hK : K.dl1 = 5) (h2 : 0 ≤ K.dl2) :
    CLarge 11 1 K ce := by sorry
