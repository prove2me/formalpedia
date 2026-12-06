-- Prove2me | solution 1 for GlobalTheory.FormalPic.FLB.gm_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:37.701478+00:00
-- url     : https://prove2.me/submissions/5fa9eaff-400b-4391-8713-c41626b5a39b

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
open GlobalTheory.FormalPic.FLB
namespace GlobalTheory.FormalPic.FLB
theorem _root_.solution (L : FLB i) {e : ℕ} {a b : L.ι} {x : X e} (h : x ∈ L.U e a ⊓ L.U e b) :
    gm (𝟙 _) x _ (L.g e a b) = gm (i e) x _ (L.g (e + 1) a b) := (eq_res_pullU_iff _ _ _ _).1 (L.g_eq e a b) x h
end GlobalTheory.FormalPic.FLB
