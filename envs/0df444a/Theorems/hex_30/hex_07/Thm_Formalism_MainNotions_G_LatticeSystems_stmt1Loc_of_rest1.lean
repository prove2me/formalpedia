-- Prove2me | Theorems.hex_30.hex_07.Thm_Formalism_MainNotions_G_LatticeSystems_stmt1Loc_of_rest1
-- name    : Formalism.MainNotions.G.LatticeSystems.stmt1Loc_of_rest1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:59:51.27371+00:00
-- url     : https://prove2.me/theorems/30075482-f1f3-5fd6-858a-8988a1773849
-- title:
--   Lattice Systems: stmt1 Loc of rest1
-- statement:
--   The Lattice Systems construction uses the stmt1 Loc of rest1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4426-L4427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4426-L4427

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.G.LatticeSystems.stmt1Loc_of_rest1 (D : Formalism.BasicNotions.D7) (h : ∀ (p : ℕ) (G : GAtP p), RemainingCountingStatement G) : RationalPlaneProblemLocal D := by sorry
