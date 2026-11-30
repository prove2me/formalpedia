-- Prove2me | Theorems.hex_22.hex_89.Thm_Formalism_MainNotions_G_LatticeSystems_restEdgeBasis
-- name    : Formalism.MainNotions.G.LatticeSystems.restEdgeBasis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:30:03.10776+00:00
-- url     : https://prove2.me/theorems/22895d75-15b8-5f8e-899a-b0469ff8c998
-- title:
--   Lattice Systems: rest Edge Basis
-- statement:
--   The Lattice Systems construction uses the rest Edge Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2216-L2221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2216-L2221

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.restEdgeBasis {p : ℕ} (G : GAtP p) (v : Fin G.P.nV) : RestEdgeBasis G v := by sorry
