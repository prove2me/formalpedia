-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.HdR.pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:52:12.952354+00:00
-- url     : https://prove2.me/submissions/71462193-b4fd-43e0-b8b2-409de8dd976a

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_HodgeCoh_pull_ptCoef_congr
import Theorems.hex_af.hex_3e.Thm_GlobalTheory_HodgeCoh_ptCoef_self
import Theorems.hex_50.hex_67.Thm_GlobalTheory_HodgeCoh_HypF_pull_id
import Theorems.hex_27.hex_b6.Thm_GlobalTheory_HodgeCoh_Hyp_pull_id
import Theorems.hex_74.hex_24.Thm_GlobalTheory_SheafPull_pull_id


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X X' X'' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {s'' : X'' ⟶ Sp k''} {σ : k →+* k'} {τ : k' →+* k''}
namespace GlobalTheory.HodgeCoh
namespace HdR
theorem _root_.solution (n : ℕ) (c : HdR s n) : HdR.pull (f := 𝟙 X) (Category.id_comp s) n c = c := by
  refine (LinearMap.congr_fun (pull_ptCoef_congr (F := OPt s) (σ := RingHom.id k)
    (fun T ↦ T.x ≫ 𝟙 X) (comp_w (over_id (Category.id_comp s)))
    (fun _ _ a ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ 𝟙 X) a.2))
    (x' := fun T ↦ T.x) (fun T ↦ T.w) (fun _ _ a ↦ a.2) (fun T ↦ Category.comp_id T.x) n) c).trans ?_
  exact (congrArg (fun m ↦ Hyp.pull m n c) ptCoef_self).trans (Hyp.pull_id c)
end HdR
end GlobalTheory.HodgeCoh
