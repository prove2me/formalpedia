-- Prove2me | Theorems.hex_1d.hex_3e.Thm_Formalism_L2_G_embLL_mem_alg
-- name    : Formalism.L2.G.embLL_mem_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:43.295418+00:00
-- url     : https://prove2.me/theorems/1d3eae0f-db61-5ccb-ac28-c0ce74c72ea5
-- title:
--   G: emb LL mem alg
-- statement:
--   The G construction uses the emb LL mem alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosBridge.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosBridge.lean#L24-L26

import Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_d3.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.G.embLL_mem_alg (D : D7) (z : D.what₂.LL) : D.what₂.embLL z ∈ algebraicClosure ℚ ℂ := by sorry
