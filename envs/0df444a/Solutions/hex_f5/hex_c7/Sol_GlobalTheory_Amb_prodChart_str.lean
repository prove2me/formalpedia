-- Prove2me | solution 1 for GlobalTheory.Amb.prodChart_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:44.365823+00:00
-- url     : https://prove2.me/submissions/86a90b02-8555-4a94-a457-bb93af499aa5

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_4f.hex_cf.Thm_GlobalTheory_Amb_sumTensEquiv_C
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
variable {X Y : Scheme.{0}} (f : X ⟶ Sp k) (g : Y ⟶ Sp k) {σ τ : Type}
variable {f g} {e : Sp (MvPolynomial σ k) ⟶ X} {e' : Sp (MvPolynomial τ k) ⟶ Y}
  {he : e ≫ f = spMap (MvPolynomial.C : k →+* MvPolynomial σ k)}
  {he' : e' ≫ g = spMap (MvPolynomial.C : k →+* MvPolynomial τ k)}
namespace GlobalTheory.Amb
theorem _root_.solution : prodChart f g e e' he he' ≫ (pullback.fst f g ≫ f) =
    spMap (MvPolynomial.C : k →+* MvPolynomial (τ ⊕ σ) k) := by
  unfold prodChart
  rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc, he,
    pullbackSpecIso_inv_fst_assoc]
  unfold spMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  refine RingHom.ext fun r => ?_
  change (sumTensEquiv (k := k) σ τ).symm (Algebra.TensorProduct.includeLeftRingHom (MvPolynomial.C r)) = MvPolynomial.C r
  rw [RingEquiv.symm_apply_eq, sumTensEquiv_C]
  rfl
end GlobalTheory.Amb
