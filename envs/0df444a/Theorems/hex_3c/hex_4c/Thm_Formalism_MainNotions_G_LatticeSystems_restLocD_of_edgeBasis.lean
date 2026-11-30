-- Prove2me | Theorems.hex_3c.hex_4c.Thm_Formalism_MainNotions_G_LatticeSystems_restLocD_of_edgeBasis
-- name    : Formalism.MainNotions.G.LatticeSystems.restLocD_of_edgeBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:21.501949+00:00
-- url     : https://prove2.me/theorems/3c4cd6d6-adfd-54f0-b915-440d87ed31a1
-- title:
--   Lattice Systems: rest Loc D of edge Basis
-- statement:
--   The Lattice Systems construction uses the rest Loc D of edge Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1977-L1981
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1977-L1981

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

theorem Formalism.MainNotions.G.LatticeSystems.restLocD_of_edgeBasis (G : GAtP p) (v : Fin G.P.nV) (hB : RestEdgeBasis G v) : RestLocD G v := by sorry
