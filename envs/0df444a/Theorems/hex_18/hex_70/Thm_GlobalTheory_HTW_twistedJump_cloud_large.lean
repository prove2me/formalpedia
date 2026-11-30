-- Prove2me | Theorems.hex_18.hex_70.Thm_GlobalTheory_HTW_twistedJump_cloud_large
-- name    : GlobalTheory.HTW.twistedJump_cloud_large
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:24:09.243328+00:00
-- url     : https://prove2.me/theorems/18700a5b-956d-5841-8b19-ab123253cc11
-- title:
--   HTW: twisted Jump cloud large
-- statement:
--   The HTW construction uses the twisted Jump cloud large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardSmallTwistedDualJumpsEqRank.lean#L50-L57

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_8a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSmallTwistedDualJumpsEqRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool)

theorem GlobalTheory.HTW.twistedJump_cloud_large (n : ℕ) (hv : ∀ i, 0 ≤ P.v i) (h : (n : ℤ) < szT P j s)
    (i : Fin (R.k - 1)) : ¬ |twistedJump P j s ⌊P.v i⌋| ≤ (n : ℤ) := by sorry
