-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.normLB_res_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:00:38.10483+00:00
-- url     : https://prove2.me/submissions/024edebd-34a6-4713-aeee-1de30e1a25ba

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_23.hex_ae.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_res_div
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}
namespace GlobalTheory.CompanionTheory.NormLB
theorem _root_.solution (hN : NormRes q N) (hL : L.IsLB) (c c' : (normLB q N hL).ι) {T : Y.Opens}
    (h : T ≤ c.1 ⊓ c'.1) :
    Semi.res h ((normLB q N hL).g c c') = Units.map (N T)
      (c.2.div hL c'.2 (q ⁻¹ᵁ T) (q.preimage_mono (h.trans inf_le_left)) (q.preimage_mono (h.trans inf_le_right))) :=
  Units.ext ((hN _ _ h _).trans (congrArg (N T) (congrArg Units.val (Frame.res_div hL c.2 c'.2 _ _ _))))
end GlobalTheory.CompanionTheory.NormLB
