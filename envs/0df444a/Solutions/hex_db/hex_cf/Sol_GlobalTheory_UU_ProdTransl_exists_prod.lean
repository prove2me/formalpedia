-- Prove2me | solution 1 for GlobalTheory.UU.ProdTransl.exists_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:48.746403+00:00
-- url     : https://prove2.me/submissions/8cecfa82-6085-4ab8-b528-874cafceaa3b

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SvalTwistOne
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubNDescentTelescope
import Definitions.hex_02.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompOneLeft
import Definitions.hex_8d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLimitUnit
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_7b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProdExpOppositeTranslates
import Theorems.hex_27.hex_18.Thm_GlobalTheory_UU_ProdTransl_comp_inv_pow
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ProdTransl
namespace GlobalTheory.UU.ProdTransl
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G} (c : CubicalStr G L)
    {T : Over S} (x : T ⟶ G) (k : ℕ)
    (σ : LB.Sec (LB.LinComb L.L (K := Fin 1) (fun _ => (snd T G).left) (fun _ => (k : ℤ))))
    (ϑ : LB.Sec (LB.LinComb L.L (K := Fin 1) (fun _ => (snd T G).left) (fun _ => ((1 : ℕ) : ℤ))))
    (ν : LB.Gen (LB.LinComb L.L (K := Fin 2) ![x.left, (1 : T ⟶ G).left] ![-1, 1])) (hν : ν.IsGen)
    (ν' : LB.Gen (LB.LinComb L.L (K := Fin 2) ![(x ^ k)⁻¹.left, (1 : T ⟶ G).left] ![-1, 1])) (hν' : ν'.IsGen) :
    ∃ τ : LB.Sec (LB.LinComb L.L (K := Fin 1) (fun _ => (snd T G).left) (fun _ => ((k + 1 : ℕ) : ℤ))),
      ∀ (T' : Over S) (ρ : T' ⟶ T ⊗ G) (z : T'.left) (J), Good L.L z J →
        sval τ ρ.left z J =
          (cubN (cubV c z J) k 1 (ρ ≫ fst T G ≫ x) (ρ ≫ snd T G) *
            cubV c z J (ρ ≫ snd T G) ((ρ ≫ fst T G ≫ x) ^ k) ((ρ ≫ fst T G ≫ x) ^ k)⁻¹ *
            (val ν (ρ.left ≫ (fst T G).left) z J ^ k * val ν' (ρ.left ≫ (fst T G).left) z J)).val *
          (sval σ (ρ.left ≫ (translT G x).left) z J * sval ϑ (ρ.left ≫ (translT G (x ^ k)⁻¹).left) z J) := by
  obtain ⟨t, ht, hv⟩ := exists_cubN c (1 : T ⊗ G ⟶ G) (fst T G ≫ x) (snd T G) k
  have hX : ∀ {T' : Over S} (ρ : T' ⟶ T), ρ ≫ (x ^ k)⁻¹ = ((ρ ≫ x) ^ k)⁻¹ := fun ρ => comp_inv_pow ρ x k
  have e₁ : ∀ u : T ⟶ G, (translT G u).left ≫ (snd T G).left = ((fst T G ≫ u) * snd T G).left := fun u =>
    congrArg (fun q => q.left) (lift_snd (fst T G) (translPt G u))
  have e₂ : (fst T G).left ≫ (1 : T ⟶ G).left = (1 : T ⊗ G ⟶ G).left :=
    congrArg (fun q => q.left) (MonObj.comp_one (M := G) (fst T G) : fst T G ≫ (1 : T ⟶ G) = 1)
  have e₃ : (fst T G).left ≫ (x ^ k)⁻¹.left = ((fst T G ≫ x) ^ k)⁻¹.left := congrArg (fun q => q.left) (hX (fst T G))
  have e₄ : (fst T G).left ≫ x.left = (fst T G ≫ x).left := rfl
  have hu : (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ t (LB.pullGen L.L (thφ G (x3 G)) thε c.t
      (lift (snd T G) (lift ((fst T G ≫ x) ^ k) ((fst T G ≫ x) ^ k)⁻¹)).left))
      (LB.mulGen L.L _ _ _ _ (GeneratorPullback.powGen L.L _ _ (LB.pullGen L.L _ _ ν (fst T G).left) k)
        (LB.pullGen L.L _ _ ν' (fst T G).left))).IsGen :=
    DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.mulGen_isGen _ _ _ _ _ _ _ ht (DVR.pullGen_isGen _ _ _ _ c.isGen _))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.powGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hν _) k)
        (DVR.pullGen_isGen _ _ _ _ hν' _))
  obtain ⟨τ, hτ⟩ := exists_sec L.isLB (φ' := fun _ : Fin 1 => (snd T G).left) (ε' := fun _ => ((k + 1 : ℕ) : ℤ))
    (fun U _ h => by
      refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·)
        ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·)
          ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) rfl
            (prod_cub (snd T G) ((fst T G ≫ x) ^ k) ((fst T G ≫ x) ^ k)⁻¹ h)))
          (Fintype.prod_sum_type _))) (Fintype.prod_sum_type _))).trans ?_
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, e₁, e₂, e₃, e₄, hX, _root_.one_mul, mul_inv_cancel, mul_inv_cancel_right]
      rw [mul_comm (snd T G) ((fst T G ≫ x) ^ k), mul_comm (snd T G) ((fst T G ≫ x) ^ k)⁻¹]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_one]
      push_cast
      module)
    (H1.SectionArithmetic.mulSec (genSec _ hu) (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.pullSec σ (translT G x).left)
      (H1.SectionArithmetic.pullSec ϑ (translT G (x ^ k)⁻¹).left)))
  refine ⟨τ, fun T' ρ z J hJ => (hτ _ _ z J hJ).trans ((H1.SectionArithmetic.sval_mulSec _ _ _ z hJ).trans (congrArg₂ (· * ·)
    ((sval_genSec _ hu _ z hJ).trans (congrArg Units.val ?_))
    ((H1.SectionArithmetic.sval_mulSec _ _ _ z hJ).trans (congrArg₂ (· * ·) (H1.SectionArithmetic.sval_pullSec _ _ _ z hJ)
      (H1.SectionArithmetic.sval_pullSec _ _ _ z hJ)))))⟩
  refine (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
    ((hv T' ρ z J hJ).trans ?_) ((val_cub c ρ hJ _ _ _).trans ?_)))
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((map_pow _ _ _).trans (congrArg (· ^ k) (val_pull hJ _ _ _)))
      (val_pull hJ _ _ _))))
  · rw [MonObj.comp_one]
  · have a : ρ ≫ (fst T G ≫ x) ^ k = (ρ ≫ fst T G ≫ x) ^ k := map_pow (preHom (G := G) ρ) _ _
    have b : ρ ≫ ((fst T G ≫ x) ^ k)⁻¹ = (ρ ≫ (fst T G ≫ x) ^ k)⁻¹ := map_inv (preHom (G := G) ρ) _
    rw [b, a]
end GlobalTheory.UU.ProdTransl
