-- Prove2me | Theorems.hex_13.hex_04.Thm_Formalism_MainNotions_DIV_Inh_shape_iff
-- name    : Formalism.MainNotions.DIV.Inh.shape_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:50:20.731129+00:00
-- url     : https://prove2.me/theorems/1304c986-434e-5138-a911-fbd2f24aa995
-- title:
--   Inh: shape iff
-- statement:
--   The Inh construction uses the shape iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L167-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L167-L167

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
variable {D : D7}
variable {L : SizeData₂ D} {X : Inst D L}

theorem Formalism.MainNotions.DIV.Inh.shape_iff (E E' : Ent D) : Shape D L X E ↔ Shape D L X E' := by sorry
