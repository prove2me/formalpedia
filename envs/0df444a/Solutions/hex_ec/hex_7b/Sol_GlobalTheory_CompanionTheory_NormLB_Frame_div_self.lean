-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.Frame.div_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:35:40.64995+00:00
-- url     : https://prove2.me/submissions/b1f9f946-c06c-4844-bacc-055b3dc843f4

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
namespace GlobalTheory.CompanionTheory.NormLB
namespace Frame
theorem _root_.solution (hL : L.IsLB) (e : Frame L W) {T : X.Opens} (hT : T ≤ W) (hT' : T ≤ W) :
    e.div hL e T hT hT' = 1 :=
  unit_ext fun x hx => by
    obtain ⟨i, hi⟩ := exists_chart hL x
    rw [e.gm_div hL e hT hT' i hx hi, mul_inv_cancel, map_one]
end Frame
end GlobalTheory.CompanionTheory.NormLB
