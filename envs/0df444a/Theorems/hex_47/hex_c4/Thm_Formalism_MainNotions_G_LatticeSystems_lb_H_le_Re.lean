-- Prove2me | Theorems.hex_47.hex_c4.Thm_Formalism_MainNotions_G_LatticeSystems_lb_H_le_Re
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_H_le_Re
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:30.919054+00:00
-- url     : https://prove2.me/theorems/47c4cb8b-d7b0-5b67-b98e-fddff742b2f2
-- title:
--   Lattice Systems: lb H le Re
-- statement:
--   The Lattice Systems construction uses the lb H le Re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1822-L1831
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1822-L1831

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

theorem Formalism.MainNotions.G.LatticeSystems.lb_H_le_Re (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) e.src ≤
      Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e := by sorry
