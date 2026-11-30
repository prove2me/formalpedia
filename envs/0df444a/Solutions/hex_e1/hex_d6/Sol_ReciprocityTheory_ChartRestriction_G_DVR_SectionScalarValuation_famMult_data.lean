-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation.famMult_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:03:42.571888+00:00
-- url     : https://prove2.me/submissions/97e327ae-e4b2-425a-a368-0226efcaa60a

import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_55.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsValGenHasVal
import Theorems.hex_78.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_genHasVal_powGen
import Theorems.hex_1b.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_exists_val_genHasVal
import Theorems.hex_75.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_ahom_c
import Theorems.hex_10.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_ahom_e
import Theorems.hex_17.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_cQ_add
import Theorems.hex_8c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_genHasVal_invGen
import Theorems.hex_5b.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_genHasVal_mulGen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  (D : DegData V (maximalIdeal V)) {Q : D.toPre.X → ℤ}
namespace ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
theorem _root_.solution (hϖ : Irreducible ϖ) (hQ : IsQ D.toPre ϖ Q) (k : ℕ) (mu α : D.toPre.X) :
    ∃ (Ix : Type) (_ : Fintype Ix) (φV : Ix → (Spec (CommRingCat.of V) ⟶ D.toPre.P.A.left)) (εV : Ix → ℤ)
      (e' : LB.Gen (LB.LinComb D.toPre.P.L φV εV)), e'.IsGen ∧
      (∀ (U : Type) [CommGroup U] (h : (D.toPre.P.A.left ⟶ D.toPre.P.A.left) → U),
        ∏ i, h (D.toPre.P.A.hom ≫ φV i) ^ εV i =
          (h (cQ D.toPre D.toPre.P.A α * cQ D.toPre D.toPre.P.A mu).left)⁻¹ * h (cQ D.toPre D.toPre.P.A α).left *
            h (cQ D.toPre D.toPre.P.A mu).left * (h (1 : D.toPre.P.A ⟶ D.toPre.P.A).left)⁻¹ *
            (h (cQ D.toPre D.toPre.P.A mu).left ^ k)⁻¹ * h (1 : D.toPre.P.A ⟶ D.toPre.P.A).left ^ k) ∧
      ∃ c₀ : FractionRing V, HasVal ϖ c₀ (k * Q mu + bOf D.toPre Q mu α) ∧
        ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of F))
          (z : Z) (J : (Z ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι), Good D.toPre.P.L z J →
          (val (DegPre.famMult D.toPre F k mu α) r z J).val =
            gs (r ≫ jFK (R := V) F) z ⊤ (scal (𝟙 _) c₀) * (val e' (r ≫ DegPre.jFR (R := V) F) z J).val := by
  have hL := D.toPre.P.isLB
  have hp := genHasVal_powGen D.toPre.P.L _ _ _ _ _ (hQ mu) k
  have h1 := genHasVal_mulGen hϖ D.toPre.P.L hL _ _ _ _ _ _ _ _ _ _ (hQ (mu + α))
    (genHasVal_invGen D.toPre.P.L hL _ _ _ _ _ (hQ mu))
  have h2 := genHasVal_mulGen hϖ D.toPre.P.L hL _ _ _ _ _ _ _ _ _ _ h1
    (genHasVal_invGen D.toPre.P.L hL _ _ _ _ _ (hQ α))
  have h3 := genHasVal_mulGen hϖ D.toPre.P.L hL _ _ _ _ _ _ _ _ _ _ h2
    (genHasVal_invGen D.toPre.P.L hL _ _ _ _ _ (rigK_val D))
  have hr := genHasVal_powGen D.toPre.P.L _ _ _ _ _ (rigK_val (ϖ := ϖ) D) k
  have h4 := genHasVal_mulGen hϖ D.toPre.P.L hL _ _ _ _ _ _ _ _ _ _
    (genHasVal_mulGen hϖ D.toPre.P.L hL _ _ _ _ _ _ _ _ _ _ hp h3) hr
  obtain ⟨e', c₀, he', hc₀, hv⟩ := exists_val_genHasVal h4
  refine ⟨_, _, _, _, e', he', fun U _ h => ?_, c₀, ?_, fun F _ _ Z r z J hJ => ?_⟩
  · simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, ahom_c, ahom_e, cQ_add]
    rw [mul_comm (cQ D.toPre D.toPre.P.A mu)]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
    module
  · have e : (k : ℤ) * Q mu + (Q (mu + α) + -Q mu + -Q α + -0) + (k : ℤ) * 0 = k * Q mu + bOf D.toPre Q mu α := by
      simp only [bOf]; ring
    exact e ▸ hc₀
  · have H := hv Z (r ≫ jFK (R := V) F) z J hJ
    unfold DegPre.famMult
    rw [val_pull hJ]
    exact H.trans (by rw [Category.assoc]; rfl)
end ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
