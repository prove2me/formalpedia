-- Prove2me | solution 1 for GlobalTheory.QuotSec.rs_coe_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:44.879559+00:00
-- url     : https://prove2.me/submissions/c1ec725a-d75f-4a8a-9077-41054e4455a2

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_05.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerPullbackSectionExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.QuotSec
variable {X : Scheme.{0}}
namespace GlobalTheory.QuotSec
theorem _root_.solution {U V : X.Opens} (h : V ≤ U) (u : Γ(X, U)ˣ) :
    rs h ((u⁻¹ : Γ(X, U)ˣ) : Γ(X, U)) = (((res h u)⁻¹ : Γ(X, V)ˣ) : Γ(X, V)) := by
  rw [← map_inv]; rfl
end GlobalTheory.QuotSec
