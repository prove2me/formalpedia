-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_to__omSecEquiv_e5549a506219
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:52:11.138355+00:00
-- url     : https://prove2.me/submissions/4520caf3-1262-4d6e-86a2-b66f0643af7d

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (s : X ⟶ Sp k) (q : ℕ) (U : X.affineOpens) (x : OmU s U.1 q) :
    letI := algΓ s
    sectionsOn.toΓ (Omega s q) U.1 (omSecEquiv s q U x) = toOm s q U.1 x := rfl
end GlobalTheory.HodgeCoh
