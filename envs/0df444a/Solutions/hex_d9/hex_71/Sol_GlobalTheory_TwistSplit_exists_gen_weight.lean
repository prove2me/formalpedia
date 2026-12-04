-- Prove2me | solution 1 for GlobalTheory.TwistSplit.exists_gen_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:48.591702+00:00
-- url     : https://prove2.me/submissions/b066e2a7-ce26-413e-af35-18c4cf2807f0

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_71.hex_16.Thm_GlobalTheory_CommPairing_commIsOf_iff
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CommPairing_weilIs_symm
import Theorems.hex_cd.hex_72.Thm_GlobalTheory_CommutatorPairing_commIsOf_iff
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_CommutatorPairing_lift_translPt
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_DescentPairing_cubN_transl
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_DescentPairing_exists_theta
import Theorems.hex_17.hex_77.Thm_GlobalTheory_DescentPairing_exists_triv
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_GlobalLift_weilIs_iff_commIsOf
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.CommutatorPairing GlobalTheory.DescentPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
namespace GlobalTheory.TwistSplit
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {L : RigLB A} (cb : CubicalStr A L)
    {T : Over S} (p₀ : T.left) (hT : ∀ p : T.left, p = p₀) (t : A ⟶ T) (ht : ∀ r : A ⟶ A, r ≫ t = t) (n : ℕ)
    (b : T ⟶ A) (hb : b ^ n = 1) :
    ∃ w : (LB.LinComb L.L (K := Fin 2)
        (fun k => (mulA A n).left ≫ ![𝟙 A.left, ((t ≫ b) * 𝟙 A).left] k) ![1, -1]).Gen, w.IsGen ∧
      ∀ (y : T ⟶ A) (c : Γ(T.left, ⊤)ˣ), y ^ n = 1 → WeilIs A L.L n y b c → ∀ (z : A.left) J, Good L.L z J →
        val w ((t ≫ y) * 𝟙 A).left z J = gm t.left z ⊤ c * val w (𝟙 A.left) z J := by
  obtain ⟨θx, rfl, -⟩ := exists_theta cb p₀ hT n b hb
  obtain ⟨u, hu, vu⟩ := exists_triv cb p₀ hT n θx
  obtain ⟨w, hw, vw⟩ := exists_gen L.isLB (K' := Fin 2)
    (φ' := fun k => (mulA A n).left ≫ ![𝟙 A.left, ((t ≫ θx.pt) * 𝟙 A).left] k) (ε' := ![1, -1]) (fun U _ h => by
      have e₁ : lift t (𝟙 A) ≫ mulT A T n ≫ translPt A θx.pt = mulA A n ≫ ((t ≫ θx.pt) * 𝟙 A) := by
        rw [← Category.assoc, mulT, comp_lift, lift_fst, lift_translPt, MonObj.comp_pow, lift_snd, MonObj.comp_mul,
          ← Category.assoc, ht, Category.comp_id]
      have e₂ : lift t (𝟙 A) ≫ (snd T A ^ n) = mulA A n := by rw [MonObj.comp_pow, lift_snd]
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      show h (lift t (𝟙 A) ≫ mulT A T n ≫ translPt A θx.pt).left ^ (-1 : ℤ) *
        h (lift t (𝟙 A) ≫ (snd T A ^ n)).left ^ (1 : ℤ) = h ((mulA A n).left ≫ 𝟙 _) ^ (1 : ℤ) *
          h (mulA A n ≫ ((t ≫ θx.pt) * 𝟙 A)).left ^ (-1 : ℤ)
      rw [e₁, e₂, Category.comp_id, _root_.mul_comm])
    (LB.invGen L.L _ _ (LB.pullGen L.L _ _ u (lift t (𝟙 A)).left))
    (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hu _))
  refine ⟨w, hw, fun y c hy hc z J hJ => ?_⟩
  obtain ⟨θy, rfl, vy⟩ := exists_theta cb p₀ hT n y hy
  have hcm := (commIsOf_iff L.isLB θx θy c⁻¹).1 ((GlobalLift.weilIs_iff_commIsOf hG hA L.isLB θx θy c⁻¹).1
    (CommPairing.weilIs_symm L.isLB hc))
  have v : ∀ r : A ⟶ A, val w r.left z J = (val u (lift t r).left z J)⁻¹ := fun r => by
    refine (vw _ r.left z J hJ).trans ((val_inv _ _).trans (congrArg (·⁻¹) ((val_pull hJ _ _ _).trans ?_)))
    rw [← Over.comp_left, comp_lift, ht, Category.comp_id]
  obtain ⟨s, hs⟩ := vu _ t z J hJ
  obtain ⟨s', hs'⟩ := vy _ t z J hJ
  have k₁ := (hcm _ t (𝟙 A) z J hJ).trans (map_inv _ _)
  have k₂ := cubN_transl (isCub_cubV cb hJ) n (t ≫ θy.pt) (𝟙 A) (t ≫ θx.pt)
    ((map_pow (preHom t) θy.pt n).symm.trans (by rw [hy]; exact map_one _))
  have t₁ := hs' (𝟙 A)
  have t₂ := hs' ((t ≫ θx.pt) * 𝟙 A)
  refine ((v _).trans (congrArg (·⁻¹) (hs _))).trans (Eq.trans ?_
    (congrArg (gm t.left z ⊤ c * ·) ((v (𝟙 A)).trans (congrArg (·⁻¹) (hs _)))).symm)
  apply Additive.ofMul.injective
  have E := fun {p q : (A.left.presheaf.stalk z)ˣ} (e : p = q) => congrArg Additive.ofMul e
  have a₁ := E t₁; have a₂ := E t₂; have a₃ := E k₂; have a₄ := E k₁
  simp only [commVal, ofMul_mul, ofMul_inv] at a₁ a₂ a₃ a₄ ⊢
  linear_combination (norm := abel) a₂ - a₄ - a₃ - a₁
end GlobalTheory.TwistSplit
