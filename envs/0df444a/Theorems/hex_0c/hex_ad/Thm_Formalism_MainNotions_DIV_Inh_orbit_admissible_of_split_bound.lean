-- Prove2me | Theorems.hex_0c.hex_ad.Thm_Formalism_MainNotions_DIV_Inh_orbit_admissible_of_split_bound
-- name    : Formalism.MainNotions.DIV.Inh.orbit_admissible_of_split_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:26:37.595057+00:00
-- url     : https://prove2.me/theorems/0cad07c7-2cf7-5702-b29e-40e4ddc31654
-- title:
--   Inh: orbit admissible of split bound
-- statement:
--   The Inh construction uses the orbit admissible of split bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L77-L79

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

theorem Formalism.MainNotions.DIV.Inh.orbit_admissible_of_split_bound (D : D7) (h3 : 3 ≤ D.host.splitBound) : OrbitParityCond D := by sorry
