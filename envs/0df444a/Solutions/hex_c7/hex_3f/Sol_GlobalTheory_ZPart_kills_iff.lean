-- Prove2me | solution 1 for GlobalTheory.ZPart.kills_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:02:18.762803+00:00
-- url     : https://prove2.me/submissions/28212a44-83b1-499b-850d-f7243a2d5c79

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_8c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_InZhIffKillsAdapted
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
theorem _root_.solution {n : ℕ} (mu : Matrix (Fin n) (Fin n) (𝓞 E)) (u : Fin n → (T ⟶ Xo.univ.t.G)) :
    letI := ptMod Xo T
    Kills Xo mu u ↔ Kl mu (fun j => Additive.ofMul (u j)) := by
  refine forall_congr' fun i => ?_
  change (List.ofFn fun j => u j ≫ Xo.univ.t.act.act (mu i j)).prod = 1 ↔
    ∑ j, Additive.ofMul (u j ≫ Xo.univ.t.act.act (mu i j)) = 0
  rw [List.prod_ofFn, ← ofMul_prod, ofMul_eq_zero]
end GlobalTheory.ZPart
