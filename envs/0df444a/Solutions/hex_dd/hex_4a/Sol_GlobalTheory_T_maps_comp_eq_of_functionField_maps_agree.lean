-- Prove2me | solution 1 for GlobalTheory.T.maps_comp_eq_of_functionField_maps_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:11:18.895328+00:00
-- url     : https://prove2.me/submissions/5770f997-2a45-4da6-bea7-982c3e0d12f8

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsCompEqOfFunctionFieldMapsAgree
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_34.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsCompEqOfFunctionFieldMapsAgreeStatement
import Theorems.hex_24.hex_68.Thm_GlobalTheory_FlagPush_Dbl_p_comp_eq_of_isHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (X Y : Var F) (φ : X.Fn →ₐ[F] Y.Fn) (f : Y.X ⟶ X.X), (ratOf X).IsHom (ratOf Y) φ f → ∀ W : Dbl Y, (∀ u : X.Fn, W.α₁ (φ u) = W.α₂ (φ u)) → W.p₁ ≫ f = W.p₂ ≫ f := by
  first | exact @GlobalTheory.FlagPush.Dbl.p_comp_eq_of_isHom | exact GlobalTheory.FlagPush.Dbl.p_comp_eq_of_isHom | (intros; apply GlobalTheory.FlagPush.Dbl.p_comp_eq_of_isHom <;> assumption)
end _root_.GlobalTheory.T
