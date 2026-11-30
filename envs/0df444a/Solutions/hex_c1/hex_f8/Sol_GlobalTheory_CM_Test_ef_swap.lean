-- Prove2me | solution 1 for GlobalTheory.CM.Test.ef_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:54:26.444869+00:00
-- url     : https://prove2.me/submissions/1848f7f0-ae28-4f68-b9b4-3c52ddaedc18

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
namespace GlobalTheory.CM.Test
theorem _root_.solution (D : Datum H) (x y : D.La) : D.EF y x = -D.EF x y := by
  have e := D.alt (x + y)
  simp only [map_add, LinearMap.add_apply, D.alt x, D.alt y] at e
  linarith
end GlobalTheory.CM.Test
