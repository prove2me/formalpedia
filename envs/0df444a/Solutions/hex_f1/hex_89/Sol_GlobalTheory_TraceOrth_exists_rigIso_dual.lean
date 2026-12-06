-- Prove2me | solution 1 for GlobalTheory.TraceOrth.exists_rigIso_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:41:10.304487+00:00
-- url     : https://prove2.me/submissions/fff96d0a-f1b2-4c32-b3d9-3eab01860361

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_d2.hex_2d.Thm_GlobalTheory_ThetaTrace_prod_iso
import Theorems.hex_92.hex_5f.Thm_GlobalTheory_TraceOrth_rig_val
import Theorems.hex_4f.hex_16.Thm_GlobalTheory_TraceOrth_val_rig
import Theorems.hex_7e.hex_72.Thm_P2M_GlobalTheory_ThetaTrace_prod_iso__761635fd6d33
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk x' ⊗ A).left ⟶ (Over.mk x ⊗ A).left}
variable {p : ℕ} {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))}
  {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
  {Ψ₄ : (Over.mk x' ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {k : ℤ} {β₄ : LB.Gen (isoLB A L Ψ₄ k)}
theorem solution (h' : IsPointed A Ψ') (hc : Ψ' ≫ Ψ = Ψ₄) (hβ : IsRigIso A L Ψ _ β)
    (hβ₀ : IsRigIso A L _ _ β₀) (hβ₄ : IsRigIso A L Ψ₄ k β₄) :
    ∃ β₂ : LB.Gen (isoLB A L (Ψ' ≫ (mulT A (Over.mk x) p).left) k), IsRigIso A L _ k β₂ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
        val β₂ r z J = val β₄ r z J * gam β β₀ (r ≫ Ψ') z J := by
  subst hc
  obtain ⟨β₂, g₂, hv⟩ := exists_gen L.isLB (φ' := isoφ A (Ψ' ≫ (mulT A (Over.mk x) p).left)) (ε' := ![k, -1])
    (fun V _ g => by
      refine (DVR.prod_sum₂ (K := Fin 2) (K' := Fin 2 ⊕ Fin 2) (U := V) _ (prod_iso' g)
        (DVR.prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (prod_iso Ψ' g)
          (DVR.prod_neg _ _ (prod_iso Ψ' g)))).trans ?_
      rw [prod_iso']
      simp only [Category.assoc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      abel)
    (LB.mulGen L.L _ _ _ _ β₄ (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ β₀ Ψ')
      (LB.invGen L.L _ _ (LB.pullGen L.L _ _ β Ψ'))))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hβ₄.2.1 (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hβ₀.2.1 _)
      (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hβ.2.1 _))))
  have hv' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
      val β₂ r z J = val β₄ r z J * gam β β₀ (r ≫ Ψ') z J := fun Z r z J hJ => by
    rw [hv _ r z J hJ, val_mul hJ, val_mul hJ, val_inv, val_pull hJ, val_pull hJ, gam]
  refine ⟨β₂, ⟨⟨?_, ?_⟩, g₂, corr_of_val L.isLB fun z J hJ => ?_⟩, hv'⟩
  · rw [Category.assoc, hβ₀.1.1, h'.1]
  · rw [← Category.assoc, h'.2, hβ₀.1.2]
  · refine (val_pull hJ _ _ _).trans ((hv' _ _ z J hJ).trans (Eq.trans ?_ (val_rig z hJ).symm))
    have e : (𝟙 Y ≫ (ptSecT A (1 : Over.mk x' ⟶ A)).left) ≫ Ψ' = 𝟙 Y ≫ (ptSecT A (1 : Over.mk x ⟶ A)).left :=
      (Category.assoc _ _ _).trans (congrArg (𝟙 Y ≫ ·) h'.2)
    have e₁ := (congrArg (fun q => gam β β₀ q z J) e).trans
      (congrArg₂ (fun u v : (Y.presheaf.stalk z)ˣ => u * v⁻¹) (rig_val hβ₀ z hJ) (rig_val hβ z hJ))
    refine (congrArg₂ (fun u v : (Y.presheaf.stalk z)ˣ => u * v) (rig_val hβ₄ z hJ) e₁).trans ?_
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    abel
