-- Prove2me | solution 1 for GlobalTheory.ZPart.pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:05.324178+00:00
-- url     : https://prove2.me/submissions/d0455be5-dc28-4ac0-b252-b407c1c77b97

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Theorems.hex_bd.hex_90.Thm_GlobalTheory_ZhStable_act_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option autoImplicit false
open GlobalTheory GlobalTheory.ZPart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (T : Over Xo.X)
variable {T}
namespace GlobalTheory.ZPart
theorem _root_.solution (m : ℕ) (x : T ⟶ Xo.univ.t.G) :
    letI := ptMod Xo T
    x ^ m = 1 ↔ (m : 𝓞 E) • Additive.ofMul x = 0 := by
  change x ^ m = 1 ↔ Additive.ofMul (x ≫ Xo.univ.t.act.act (m : 𝓞 E)) = 0
  rw [ZhStable.act_natCast Xo m, MonObj.comp_pow, Category.comp_id, ofMul_eq_zero]
end GlobalTheory.ZPart
