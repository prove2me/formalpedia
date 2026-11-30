-- Prove2me | Theorems.hex_3f.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_restHfin
-- name    : Formalism.MainNotions.G.LatticeSystems.restHfin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:30.501001+00:00
-- url     : https://prove2.me/theorems/3f3a974c-9591-5fe8-aa11-c245d3afe3f0
-- title:
--   Lattice Systems: rest Hfin
-- statement:
--   The Lattice Systems construction uses the rest Hfin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2302-L2305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2302-L2305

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.restHfin (G : GAtP p) : RestHfin G := by sorry
