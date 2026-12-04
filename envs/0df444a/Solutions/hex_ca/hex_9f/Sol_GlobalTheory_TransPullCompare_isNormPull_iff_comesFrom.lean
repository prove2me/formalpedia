-- Prove2me | solution 1 for GlobalTheory.TransPullCompare.isNormPull_iff_comesFrom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:02:00.155835+00:00
-- url     : https://prove2.me/submissions/0ec2999e-b792-4792-bcb5-00794e7c9d97

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Theorems.hex_cd.hex_a6.Thm_GlobalTheory_TransPullCompare_exists_rel_gen
import Theorems.hex_0a.hex_ef.Thm_GlobalTheory_TransPullCompare_exists_rel_iso
import Theorems.hex_ee.hex_96.Thm_GlobalTheory_TransPullCompare_Rel_isGen_iff
import Theorems.hex_4b.hex_65.Thm_GlobalTheory_TransPullCompare_exists_loc
import Theorems.hex_e1.hex_6d.Thm_GlobalTheory_TransPullCompare_lift_left_snd
import Theorems.hex_1d.hex_22.Thm_GlobalTheory_TransPullCompare_Rel_germ_isoVal
import Theorems.hex_2d.hex_b6.Thm_GlobalTheory_TransPullCompare_Rel_stalk_val
import Theorems.hex_50.hex_61.Thm_GlobalTheory_TransPullCompare_some_good
import Theorems.hex_b6.hex_7c.Thm_GlobalTheory_TransPullCompare_stU_inj
import Theorems.hex_32.hex_5a.Thm_GlobalTheory_TransPullCompare_Rel_twist_iff
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TransPullCompare_Rel_norm_iff
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_TransPullCompare_isNormEnd_iff
import Theorems.hex_57.hex_4a.Thm_GlobalTheory_TransPullCompare_exists_pull_gen
import Theorems.hex_3b.hex_e1.Thm_GlobalTheory_TransPullCompare_isNormPull_iff_gen
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_d7.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_two
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
open GlobalTheory GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
namespace GlobalTheory.TransPullCompare
theorem _root_.solution (φ : A ⟶ A) [IsMonHom φ] (a b : ℤ) {T : Over X} (s : LB.Sec (LPow A L.L b T))
    (s' : LB.Sec (LPow A L.L a T)) : IsNormPull A L φ a b s s' ↔
      ∃ (w₀ : LB.Iso (PullPow L.L (snd (𝟙_ (Over X)) A ≫ φ) b) (PowOver L.L a (𝟙_ (Over X))))
        (w : LB.Iso (PullPow L.L (snd T A ≫ φ) b) (PowOver L.L a T)),
        IsNormalisedIso L φ a b _ w₀ ∧ ComesFrom w₀ w ∧ IsNormalisedIso L φ a b T w ∧ Carries w s s' := by
  have hL := L.isLB
  rw [isNormPull_iff_gen]
  constructor
  · rintro ⟨α₀, α, h₀, n₀, hα, hv, tw⟩
    obtain ⟨α₁, hα₁, hv₁⟩ := exists_pull_gen hL α₀ h₀ (𝟙_ (Over X))
    obtain ⟨w₀, r₀⟩ := exists_rel_iso rfl α₁
    obtain ⟨w, r⟩ := exists_rel_iso rfl α
    rw [isNormEnd_iff] at n₀
    refine ⟨w₀, w, (r₀.norm_iff hα₁).1 fun W t z J hJ => ?_, fun W t v i j hi hj => unit_ext fun z _ => ?_,
      (r.norm_iff hα).1 fun W t z J hJ => ?_, (r.twist_iff hL hα s s').1 tw⟩
    · rw [hv₁ _ _ z J hJ, lift_left_snd, n₀ W z J hJ]
    · obtain ⟨J, hJ⟩ := some_good hL z
      rw [r.germ_isoVal hα _ _ _ _ _ _ _ _ z hJ, r₀.germ_isoVal hα₁ _ _ _ _ _ _ _ _ z hJ, hv _ _ _ z J hJ,
        hv₁ _ _ z J hJ, lift_left_snd]
    · rw [hv _ _ _ z J hJ, n₀ W z J hJ]
  · rintro ⟨w₀, w, n₀, hc, n, c⟩
    obtain ⟨α₁, r₀⟩ := exists_rel_gen rfl w₀
    obtain ⟨α, r⟩ := exists_rel_gen rfl w
    have hα₁ := r₀.isGen_iff.2 n₀.1
    have hα := r.isGen_iff.2 n.1
    let q : A ⟶ 𝟙_ (Over X) ⊗ A := lift (toUnit A) (𝟙 A)
    obtain ⟨α₀, h₀, hv₀⟩ := exists_gen hL (φ' := ![𝟙 A.left, φ.left]) (ε' := ![a, -b])
      (fun U _ f => by
        refine (prod_two q _ _ a (-b) f).trans ?_
        rw [lift_snd, lift_snd_assoc, Category.id_comp, Fin.prod_univ_two]; rfl)
      (LB.pullGen L.L _ _ α₁ q.left) (DVR.pullGen_isGen _ _ _ _ hα₁ _)
    have hv : ∀ (W : Over X) (v : W ⟶ A) (z : W.left) (J), Good L.L z J →
        val α₀ v.left z J = val α₁ (lift (toUnit W) v).left z J := fun W v z J hJ => by
      rw [hv₀ _ _ z J hJ, val_pull hJ, ← Over.comp_left, comp_lift, comp_toUnit, Category.comp_id]
    refine ⟨α₀, α, h₀, (isNormEnd_iff α₀).2 fun W z J hJ => ?_, hα, fun W t v y J hJ => ?_,
      (r.twist_iff hL hα s s').2 c⟩
    · rw [hv W 1 z J hJ, (r₀.norm_iff hα₁).2 n₀ W _ z J hJ]
    · rw [hv W v y J hJ]
      obtain ⟨W', p, z, rfl, inj, hl⟩ := exists_loc y hJ ![v, v ≫ φ]
      have hj : Lands L.L ((p ≫ v) ≫ φ) (J (v ≫ φ).left) := (Category.assoc p v φ).symm ▸ hl 1
      apply stU_inj inj
      exact (r.stalk_val p z hJ t v _ (lift_snd_assoc _ _ _) rfl rfl (lift_snd_assoc _ _ _) (hl 0) hj).trans
        ((congrArg _ (hc W' (p ≫ t) (p ≫ v) _ _ (hl 0) hj)).trans
          (r₀.stalk_val p z hJ _ v _ (lift_snd_assoc _ _ _) (comp_toUnit p) rfl (lift_snd_assoc _ _ _) (hl 0) hj).symm)
end GlobalTheory.TransPullCompare
