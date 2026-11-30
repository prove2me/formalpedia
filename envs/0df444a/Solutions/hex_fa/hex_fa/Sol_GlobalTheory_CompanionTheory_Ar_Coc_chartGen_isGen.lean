-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.chartGen_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:33.319867+00:00
-- url     : https://prove2.me/submissions/71dd20be-1e00-43c5-87a2-9a20ef171151

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_72.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDifferenceGenerator
import Theorems.hex_ec.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Coc_gm_chartGen
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc
variable {X Y Z : Scheme.{0}} (L : LB X)
namespace GlobalTheory.CompanionTheory.Ar.Coc
theorem _root_.solution (hL : L.IsLB) (f f' : Y ⟶ X) (b : L.ι) (hb : ∀ y, f y ∈ L.U b) (hb' : ∀ y, f' y ∈ L.U b) :
    (chartGen L f f' b hb hb').IsGen := by
  intro (i : Fin 2 → L.ι) (j : Fin 2 → L.ι)
  refine unit_ext fun y hy => ?_
  have hi : (𝟙 Y) y ∈ LB.wchart L ![f, f'] i := hy.1
  have hj : (𝟙 Y) y ∈ LB.wchart L ![f, f'] j := hy.2
  have hi0 : (𝟙 Y ≫ f) y ∈ L.U (i 0) := LB.wchart_le L ![f, f'] i 0 hy.1
  have hi1 : (𝟙 Y ≫ f') y ∈ L.U (i 1) := LB.wchart_le L ![f, f'] i 1 hy.1
  have hj0 : (𝟙 Y ≫ f) y ∈ L.U (j 0) := LB.wchart_le L ![f, f'] j 0 hy.2
  have hj1 : (𝟙 Y ≫ f') y ∈ L.U (j 1) := LB.wchart_le L ![f, f'] j 1 hy.2
  have hb0 : (𝟙 Y ≫ f) y ∈ L.U b := hb y
  have hb1 : (𝟙 Y ≫ f') y ∈ L.U b := hb' y
  have A := gm_chartGen L f f' b hb hb' i (𝟙 Y) y hi
  have B := gm_chartGen L f f' b hb hb' j (𝟙 Y) y hj
  have C := gm_linComb L ![f, f'] ![1, -1] (𝟙 Y) y i j hi hj
  refine ((gm_res _ y _ hy _).trans A).trans (Eq.symm ((map_mul _ _ _).trans
    ((congrArg₂ (· * ·) C ((gm_res _ y _ hy _).trans B)).trans ?_)))
  have T : (∏ k, gm (𝟙 Y ≫ (![f, f'] : Fin 2 → (Y ⟶ X)) k) y (L.U (i k) ⊓ L.U (j k)) (L.g (i k) (j k)) ^
      (![1, -1] : Fin 2 → ℤ) k) = gm (𝟙 Y ≫ f) y _ (L.g (i 0) (j 0)) * (gm (𝟙 Y ≫ f') y _ (L.g (i 1) (j 1)))⁻¹ :=
    (Fin.prod_univ_two _).trans (congrArg₂ (· * ·) (zpow_one _) (zpow_neg_one _))
  rw [T, ← gm_cocycle hL (𝟙 Y ≫ f) y hi0 hj0 hb0, ← gm_cocycle hL (𝟙 Y ≫ f') y hi1 hj1 hb1, mul_inv]
  exact mul_mul_mul_comm _ _ _ _
end GlobalTheory.CompanionTheory.Ar.Coc
