-- Prove2me | Theorems.hex_22.hex_48.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e
-- name    : P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:07.123375+00:00
-- url     : https://prove2.me/theorems/2248050c-5818-5334-883e-a8f1b3ef2f0e
-- title:
--   P2 M Formalism Main Notions G Lattice Systems lb Hdual le Re  bd5b1cbc140e: P2 M Formalism Main Notions G Lattice Systems lb Hdual le Re  bd5b1cbc140e
-- statement:
--   The P2 M Formalism Main Notions G Lattice Systems lb Hdual le Re  bd5b1cbc140e construction uses the P2 M Formalism Main Notions G Lattice Systems lb Hdual le Re  bd5b1cbc140e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1833-L1846
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1833-L1846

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

theorem P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e (G : GAtP p) (v : Fin G.P.nV) (hE : RestEdgeLat G v)
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) (he : IsEdge p (G.P.n' v) G.P.r e) :
    dualLat G.O G.Kf (HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) e.tgt) ≤
      Re' p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e := by sorry

alias «Formalism».«MainNotions».«G».«LatticeSystems».«lb_Hdual_le_Re'» := P2M_Formalism_MainNotions_G_LatticeSystems_lb_Hdual_le_Re__bd5b1cbc140e
