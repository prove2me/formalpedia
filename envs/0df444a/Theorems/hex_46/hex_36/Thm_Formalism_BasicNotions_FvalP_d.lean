-- Prove2me | Theorems.hex_46.hex_36.Thm_Formalism_BasicNotions_FvalP_d
-- name    : Formalism.BasicNotions.FvalP_d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:42.378355+00:00
-- url     : https://prove2.me/theorems/46361ffe-d867-402c-abf2-989430ad75da
-- title:
--   Basic Notions: Fval P d
-- statement:
--   The Basic Notions construction uses the Fval P d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L201-L203

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}

theorem Formalism.BasicNotions.FvalP_d (hg : p ∉ L.gTypes) (hd : D.host.cls p = PrimeClass.ramD) : FvalP L j p = FRamD D j := by sorry
