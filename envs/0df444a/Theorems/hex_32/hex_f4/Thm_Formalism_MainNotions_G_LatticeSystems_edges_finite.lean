-- Prove2me | Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_G_LatticeSystems_edges_finite
-- name    : Formalism.MainNotions.G.LatticeSystems.edges_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:56:06.903402+00:00
-- url     : https://prove2.me/theorems/32f45ae6-9407-5ffb-ae6b-de232c81a58b
-- title:
--   Lattice Systems: edges finite
-- statement:
--   The Lattice Systems construction uses the edges finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L573-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L573-L575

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
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.edges_finite (G : GAtP p) (v : Fin G.P.nV) (L : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) :
    {L'' : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v) | IsEdge p (G.P.n' v) G.P.r ⟨L'', L⟩}.Finite := by sorry
