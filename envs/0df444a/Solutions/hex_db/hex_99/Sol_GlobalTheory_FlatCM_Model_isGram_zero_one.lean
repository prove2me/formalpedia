-- Prove2me | solution 1 for GlobalTheory.FlatCM.Model.isGram_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:40.847926+00:00
-- url     : https://prove2.me/submissions/8ef67eea-a67a-4593-aad2-7bdf6eab0a5d

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil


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
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.Model
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ}
namespace GlobalTheory.FlatCM.Model
theorem _root_.solution (X : CMObj H K ρ σ₁ 0 1) : IsGram X 0 (fun _ _ => X.hh (Sum.inr 0)) :=
  ⟨fun a => a.elim0, fun a b => by
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    exact X.weil (Sum.inr 0)⟩
end GlobalTheory.FlatCM.Model
