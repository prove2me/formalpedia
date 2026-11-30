-- Prove2me | Theorems.hex_08.hex_9e.Thm_Formalism_L2_G_Model_lo_blockAct_comp
-- name    : Formalism.L2.G.Model.lo_blockAct_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:31:20.231149+00:00
-- url     : https://prove2.me/theorems/089e3042-d4a7-4622-b57e-c442e88b4cb5
-- title:
--   Model: lo block Act comp
-- statement:
--   The Model construction uses the lo block Act comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean#L9-L17

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0

theorem Formalism.L2.G.Model.lo_blockAct_comp (K : Type) [CommRing K] {S : Type} {k n : ℕ} (M N : S → Matrix (Fin k) (Fin k) K) :
    (blockAct K (n := n) M).comp (blockAct K N) = blockAct K (fun s => N s * M s) := by sorry
