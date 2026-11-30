-- Prove2me | Theorems.hex_0c.hex_42.Thm_Formalism_MainNotions_G_LatticeSystems_lb_tw_p
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_tw_p
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:47.005038+00:00
-- url     : https://prove2.me/theorems/0c4204fc-beff-5f30-973a-922e78633884
-- title:
--   Lattice Systems: lb tw p
-- statement:
--   The Lattice Systems construction uses the lb tw p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1869-L1872
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1869-L1872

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

theorem Formalism.MainNotions.G.LatticeSystems.lb_tw_p (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (x : Fin (G.P.m + 1) → G.P.Qq v) (i : Fin (G.P.m + 1)) :
    twistVec (G.P.ι v) (G.P.σ v) s ((p : G.P.W v) • x) i = (p : G.Kf) * G.P.ι v ((G.P.σ v ^ s) (x i)) := by sorry
