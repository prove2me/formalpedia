-- Prove2me | Theorems.hex_0c.hex_4f.Thm_GlobalTheory_HTW_winClusters_exists_step
-- name    : GlobalTheory.HTW.winClusters_exists_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:57:33.367367+00:00
-- url     : https://prove2.me/theorems/0c4f3e69-9d44-59f1-a4d5-d167fb160c45
-- title:
--   HTW: win Clusters exists step
-- statement:
--   The HTW construction uses the win Clusters exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindow.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CyclicWordMarkedClustersOfAtMostTwoInWindow.lean#L8-L19

import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_00.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersOfAtMostTwoInWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.winClusters_exists_step {n : ℕ} (th : ZMod n → Prop) (j : ℕ) (x : ZMod n) :
    ∃ s : ℕ, s ≤ j ∧ (s = 0 → ∀ q : ℕ, 1 ≤ q → q ≤ j → ¬ th (x + q)) ∧ (0 < s → th (x + s)) ∧
      ∀ q : ℕ, 0 < q → q < s → ¬ th (x + q) := by sorry
