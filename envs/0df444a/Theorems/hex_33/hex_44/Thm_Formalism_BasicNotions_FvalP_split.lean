-- Prove2me | Theorems.hex_33.hex_44.Thm_Formalism_BasicNotions_FvalP_split
-- name    : Formalism.BasicNotions.FvalP_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:35:18.154043+00:00
-- url     : https://prove2.me/theorems/33448226-c318-5e8c-9ed4-67eb053ee362
-- title:
--   Basic Notions: Fval P split
-- statement:
--   The Basic Notions construction uses the Fval P split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L212-L219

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

theorem Formalism.BasicNotions.FvalP_split (hg : p ∉ L.gTypes) (hc : D.host.cls p = PrimeClass.splitK ∨ D.host.cls p = PrimeClass.ram2 ∨
    D.host.cls p = PrimeClass.ramQ) : FvalP L j p = 0 := by sorry
