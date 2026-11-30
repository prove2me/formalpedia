-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.exists_chart_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:53:18.351777+00:00
-- url     : https://prove2.me/submissions/c6cb2c62-f9ed-4cbf-9ade-d9123602c3a3

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent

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
theorem _root_.solution {q : X ⟶ Y} (hq : IsClosedMap q) {y : Y} {W : X.Opens} (hW : ∀ x : X, q x = y → x ∈ W)
    (e : Frame L W) : ∃ c : Σ V : Y.Opens, Frame L (q ⁻¹ᵁ V), y ∈ c.1 := by
  let V : Y.Opens := ⟨(q '' (W : Set X)ᶜ)ᶜ, (hq _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hle : q ⁻¹ᵁ V ≤ W := fun x hx => by_contra fun h => hx ⟨x, h, rfl⟩
  exact ⟨⟨V, e.res hle⟩, fun ⟨x, hx, h⟩ => hx (hW x h)⟩
end GlobalTheory.CompanionTheory.NormLB
