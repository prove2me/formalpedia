-- Prove2me | solution 1 for GlobalTheory.EtaVal.NullMove.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:54:22.893596+00:00
-- url     : https://prove2.me/submissions/3ace937f-b59c-4fc6-a6f4-f960060c088d

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormalisedThetaConstantOfUniversalOriginValue
import Theorems.hex_24.hex_4b.Thm_GlobalTheory_EtaVal_NullMove_one_comm
import Theorems.hex_df.hex_f0.Thm_GlobalTheory_EtaVal_NullMove_eSec_comm
import Theorems.hex_ee.hex_c1.Thm_GlobalTheory_EtaVal_NullMove_sv_valueAt
import Theorems.hex_8c.hex_9e.Thm_GlobalTheory_EtaVal_NullMove_val_rigT_pow
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3a.hex_08.Thm_GlobalTheory_ArcTransport_base_comm
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_61.hex_0a.Thm_GlobalTheory_SymLiftOdd_exists_symLift
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_20.hex_ef.Thm_GlobalTheory_TranslMove_base_comm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_93.hex_46.Thm_GlobalTheory_TranslMove_exists_normMul
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_TranslMove_exists_symLift
import Theorems.hex_47.hex_44.Thm_GlobalTheory_TranslMove_lift_comm
import Theorems.hex_a0.hex_20.Thm_GlobalTheory_TranslMove_pt_pow
import Theorems.hex_ab.hex_17.Thm_GlobalTheory_TranslMove_secRel_twist
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_TranslMove_val_move
import Theorems.hex_96.hex_ef.Thm_GlobalTheory_TranslMove_val_rigPow
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.NullMove
open GlobalTheory.TranslMove GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} {L₀ : LB G.left} {L₁ : LB A.left}
namespace GlobalTheory.EtaVal.NullMove
theorem _root_.solution [IsCommMonObj G] [IsCommMonObj A] (hp : IsGrpPullback A G f φ)
    {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left} {M₀ : RigLB G} (hL₁ : L₁.IsLB)
    {ρ : LB.Gen (L₁.pull (eSec A))} {w : LB.Iso L₁ (M₀.L.pull φ)} (hw : w.IsGen)
    {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
    (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
    (hρ : PMaps w (K := PUnit) (fun _ => eSec A) (fun _ => eSec G) (fun _ => 1) ρ M₀.rig f) (N : ℕ)
    (hk : ∀ θ : ThetaGrp A L₁ ((N : ℤ) ^ 2) T, θ.pt ^ (N ^ 2) = 1)
    {s₀ : LB.Sec (LPow G M₀.L 1 T₀)} {s : LB.Sec (LPow A L₁ 1 T)} (hs : SecRel w Ψ s₀ s)
    {x : T ⟶ A} {y y' : T₀ ⟶ G} (hx : τ ≫ y.left = x.left ≫ φ)
    {F₀ : LB.Sec (LPow G M₀.L ((N : ℤ) ^ 2) T₀)} (H : IsVtOver G M₀ N (fun t => t = y) s₀ y' F₀)
    {v : Γ(T₀.left, ⊤)} (hv : IsValueAt G M₀.L ((N : ℤ) ^ 2) F₀ 1 (rigT G M₀.L M₀.rig T₀ ((N : ℤ) ^ 2)) v)
    {k : ℤ} (hN : (N : ℤ) ^ 2 = k) :
    ∃ (t : LB.Sec (LPow A L₁ k T))
      (α : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![(snd T A).left, (snd T A ^ N).left] ![k, -1]))
      (s₁ : LB.Sec (LPow A L₁ k T)) (θ : ThetaGrp A L₁ k T),
      α.IsGen ∧ LB.Gen.Corr L₁ _ _ _ _ (LB.pullGen L₁ _ _ α (ptSecT A 1).left) (rigT A L₁ ρ T (k - 1)) ∧
      IsTwistPull A L₁ (mulT A T N) (snd T A ^ N) (lift_snd _ _) k 1 α s s₁ ∧
      SymLift A L₁ k (N ^ 2) x θ ∧ IsActOf A L₁ k θ s₁ t ∧
      ∀ z J, Good L₁ z J → sv A t (ptSecT A 1).left z J = gs τ z ⊤ v * (val (rigT A L₁ ρ T k) (𝟙 _) z J).val := by
  subst hN
  have he := eSec_comm hp
  have hτ := base_comm hp hx
  obtain ⟨_, β₀, β, r₁, V, -, rfl, g₀, n₀, cβ, tw, sl, ac⟩ := H
  obtain ⟨α₀, gα₀, nα₀, v₀⟩ := exists_normMul hp M₀.isLB hL₁ hw he hρ N g₀ n₀
  obtain ⟨α, gα, cα⟩ := NormMulUniv.exists_pull hL₁ α₀ gα₀ T
  have vα : GenRel w Ψ β α := fun Z r z J₀ J hJ₀ hJ => by
    rw [val_corr hJ₀ cβ, val_pull hJ₀, val_corr hJ cα, val_pull hJ, Category.assoc, h₂, ← Category.assoc,
      v₀ Z _ z J₀ J hJ₀ hJ, Category.comp_id, Category.assoc, ← Over.comp_left, MonObj.comp_pow, Category.comp_id]
  obtain ⟨s₁, tw'⟩ := VVRank.exists_isTwistPull A (ψ := mulT A T N) (hm := lift_snd _ _) (b := 1) hL₁ gα s
  have R₁ := secRel_twist (lift_comm h₁ (pt_pow hp h₂ N) h₂) vα tw tw' hs
  obtain ⟨U, l₁, a₁⟩ := exists_symLift hp M₀.isLB hL₁ hw h₁ h₂ hk hx sl
  obtain ⟨t, b₁, R₂⟩ := a₁ _ _ _ ac R₁
  have o₁ : (ptSecT A (1 : T ⟶ A)).left ≫ (snd T A).left = T.hom ≫ eSec A := by
    rw [← Over.comp_left, ptSecT, lift_snd]; rfl
  refine ⟨t, α, s₁, U, gα, corr_of_val hL₁ fun z J hJ => ?_, tw', l₁, b₁, fun z J hJ => ?_⟩
  · have a := (val_pull hJ α₀ (eSec A) T.hom).symm.trans ((val_corr hJ nα₀ T.hom).trans ((val_mul hJ _ _ _).trans
      (congrArg₂ (· * ·) (val_rigPow _ _ _ _ _) (val_inv _ _))))
    refine (val_pull hJ _ _ _).trans ((val_corr hJ cα _).trans ((val_pull hJ _ _ _).trans
      (Eq.trans ?_ (val_rigT_pow ρ T _ _ hJ).symm)))
    rw [Category.id_comp, Category.id_comp, o₁, zpow_sub_one]
    exact a
  · obtain ⟨J₀, hJ₀⟩ := exists_good_pt M₀.isLB z
    have o₂ : (ptSecT A (1 : T ⟶ A)).left ≫ Ψ = τ ≫ (ptSecT G (1 : T₀ ⟶ G)).left := by
      have e₁ : ((ptSecT A (1 : T ⟶ A)).left ≫ Ψ) ≫ (fst T₀ G).left =
          (τ ≫ (ptSecT G (1 : T₀ ⟶ G)).left) ≫ (fst T₀ G).left := by
        rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, ptSecT, ptSecT,
          lift_fst, lift_fst, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
      have e₂ : ((ptSecT A (1 : T ⟶ A)).left ≫ Ψ) ≫ (snd T₀ G).left =
          (τ ≫ (ptSecT G (1 : T₀ ⟶ G)).left) ≫ (snd T₀ G).left := by
        rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, ptSecT, ptSecT,
          lift_snd, lift_snd, one_comm hp hτ]
      exact pullback.hom_ext e₁ e₂
    have a₁ := R₂ _ (ptSecT A 1).left z J₀ J hJ₀ hJ
    have a₂ := (sv_valueAt hv τ hJ₀).trans
      (congrArg (fun u => gs τ z ⊤ v * Units.val u) (val_rigT_pow M₀.rig T₀ _ τ hJ₀))
    have a₃ := val_move (fun _ => he) hρ T.hom hJ₀ hJ
    rw [Fintype.prod_unique, zpow_one] at a₃
    rw [o₂, a₂, hτ, o₁] at a₁
    have a₄ := a₁.symm.trans (congrArg (fun u => gs τ z ⊤ v * Units.val (u ^ ((N : ℤ) ^ 2))) a₃)
    rw [mul_zpow, Units.val_mul, _root_.mul_left_comm] at a₄
    rw [val_rigT_pow ρ T _ _ hJ, Category.id_comp]
    exact (Units.mul_right_inj _).1 a₄
end GlobalTheory.EtaVal.NullMove
