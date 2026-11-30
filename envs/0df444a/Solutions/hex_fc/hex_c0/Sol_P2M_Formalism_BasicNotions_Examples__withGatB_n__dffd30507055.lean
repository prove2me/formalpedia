-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__withGatB_n__dffd30507055
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:37:22.789216+00:00
-- url     : https://prove2.me/submissions/87c22971-2562-4cc4-bda4-fc57dbc74522

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_1f.hex_0b.Thm_P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (v) :
    ((withGatB D h0 rOf B).gat u w h).P.n' v = addOrderOf (hP D (D.what₂.places.resChar w)) :=
  order_gPsi D (served_of h)
end Formalism.BasicNotions.Examples₂
