-- Prove2me | Theorems.hex_48.hex_0a.Thm_Formalism_MainNotions_DIV_Inh_exists_large_constants
-- name    : Formalism.MainNotions.DIV.Inh.exists_large_constants
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:49:28.549578+00:00
-- url     : https://prove2.me/theorems/480ad3df-8bd5-5991-8d13-9584629aa997
-- title:
--   Inh: exists large constants
-- statement:
--   The Inh construction uses the exists large constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L88-L104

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

theorem Formalism.MainNotions.DIV.Inh.exists_large_constants (C6 C : ℝ) (hC : 0 ≤ C) :
    ∃ (K : Formalism.MainNotions.G.Consts) (ce : ErrC), CLarge C6 C K ce ∧ K.Nonneg ∧ ce.Large := by sorry
