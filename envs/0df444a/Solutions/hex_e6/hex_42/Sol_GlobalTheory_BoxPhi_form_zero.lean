-- Prove2me | solution 1 for GlobalTheory.BoxPhi.form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:50:12.733326+00:00
-- url     : https://prove2.me/submissions/565f6a23-1eb5-45d5-87eb-33a44b71f609

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_cd.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_fam
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxPhi
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D D' : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
variable (D')
namespace GlobalTheory.BoxPhi
theorem _root_.solution (k : ℕ) (y α : D'.X) (b : TF (R := R) F ⟶ D'.P.A) {U : Type} [CommGroup U]
    (h : ((TF (R := R) F).left ⟶ D'.P.A.left) → U) :
    ∏ a, h ((DegPre.zF D' F).left ≫ DegPre.phiφ D' F y α b a) ^ DegPre.deltaε k a =
      (∏ a, h (DegPre.gtφ D' F b α a) ^ DegPre.gtε a) * ∏ a, h (DegPre.lineφ D' F b a) ^ DegPre.lineε k a := by
  have p₃ := prod_fam D' F (DegPre.zF D' F) (α + y) k h
  have p₄ := prod_fam D' F (DegPre.zF D' F ≫ DegPre.trPt D' F b) α k h
  have z₁ : DegPre.zF D' F ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have z₂ : DegPre.zF D' F ≫ DegPre.prB D' F = 1 := lift_snd _ _
  have z₃ : (DegPre.zF D' F ≫ DegPre.trPt D' F b) ≫ DegPre.prB D' F = b := by
    rw [Category.assoc, tr_pr, MonObj.comp_mul, z₂, ← Category.assoc, z₁, Category.id_comp, _root_.one_mul]
  rw [z₂, _root_.mul_one] at p₃
  rw [z₃] at p₄
  simp only [Over.comp_left, Category.assoc] at p₄
  refine (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _ p₃ (prod_neg _ _ p₄)).trans ?_
  rw [Fin.prod_univ_four, Fin.prod_univ_two]
  show _ = h (cP D' _ α * b).left ^ (-1 : ℤ) * h (cP D' _ α).left ^ (1 : ℤ) * h b.left ^ (1 : ℤ) *
      h (1 : TF (R := R) F ⟶ D'.P.A).left ^ (-1 : ℤ) *
      (h (1 : TF (R := R) F ⟶ D'.P.A).left ^ (k : ℤ) * h b.left ^ (-(k : ℤ)))
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
  module
end GlobalTheory.BoxPhi
