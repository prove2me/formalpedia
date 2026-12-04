-- Prove2me | solution 1 for GlobalTheory.RigPullExp.gen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:37.454581+00:00
-- url     : https://prove2.me/submissions/98180b47-b6cc-4ddb-9150-58677e99b55b

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_d2.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePullExpands
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalisedPullbackSectionExpandsFamily
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_38.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SectionNormMultipleAgree
import Theorems.hex_f3.hex_b8.Thm_GlobalTheory_RigPullExp_val_rigT
import Theorems.hex_82.hex_ea.Thm_GlobalTheory_RigPullExp_surj_GF
import Theorems.hex_82.hex_cb.Thm_GlobalTheory_RigPullExp_cmp_fst
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_RigPullExp_snd_endK
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_fe.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RigidNormaliserGenerators_cmp_snd
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_1e.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen_of_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExp
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
  (F : Type) [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.RigPullExp
theorem _root_.solution (hG : GlobalFnsSt) (U : UnifPre (maximalIdeal V) D A G) (φ : G ⟶ G) (k N : ℕ) (hN : 0 < N)
    (u : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![gK, endK φ ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hu : u.IsGen)
    (hc : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u unitK)
      (LB.pullGen U.LG.L _ _ (GeneratorPullback.powGen U.LG.L _ _ U.LG.rig (k * (N - 1))) (jK V)))
    (α : LB.Gen (LB.LinComb U.LG.L (K := Fin 2)
      ![(snd (TF (R := V) F) G).left, (snd (TF (R := V) F) G ≫ φ).left] ![((k * N : ℕ) : ℤ), -(k : ℤ)]))
    (hα : α.IsGen)
    (hc' : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ α (ptSecT G (1 : TF (R := V) F ⟶ G)).left)
      (rigT G U.LG.L U.LG.rig (TF (R := V) F) (((k * N : ℕ) : ℤ) - k)))
    (y : (UnifPre.GF (G := G) F).left) (J) (hJ : Good U.LG.L y J) :
    val α (RigidNormaliserGenerators.cmp G F) y J = val u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left y J := by
  have hL := U.LG.isLB
  obtain ⟨e, e₁, e₂⟩ : ∃ e : Spec (CommRingCat.of F) ⟶ (UnifPre.GF (G := G) F).left,
      e ≫ (fst (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left = 𝟙 _ ∧
      e ≫ (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left = jFK (R := V) F ≫ unitK :=
    ⟨pullback.lift (f := jFK (R := V) F) (g := pullback.snd G.hom (jK V)) (𝟙 _) (jFK (R := V) F ≫ unitK) (by
      have : unitK ≫ pullback.snd G.hom (jK V) = 𝟙 _ := pullback.lift_snd _ _ _
      rw [Category.assoc, this, Category.id_comp]
      exact (Category.comp_id _).symm), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have e₃ : e ≫ RigidNormaliserGenerators.cmp G F = (ptSecT G (1 : TF (R := V) F ⟶ G)).left := by
    refine pullback.hom_ext (f := (TF (R := V) F).hom) (g := G.hom) ?_ ?_
    · change (_ ≫ _) ≫ (fst (TF (R := V) F) G).left = _ ≫ (fst (TF (R := V) F) G).left
      rw [Category.assoc, cmp_fst, e₁, ← Over.comp_left, ptSecT, lift_fst]
      rfl
    · change (_ ≫ _) ≫ (snd (TF (R := V) F) G).left = _ ≫ (snd (TF (R := V) F) G).left
      have hu : unitK ≫ (gK : pullback G.hom (jK V) ⟶ G.left) = jK V ≫ eSec G := pullback.lift_fst _ _ _
      rw [Category.assoc, RigidNormaliserGenerators.cmp_snd, ← Over.comp_left, ptSecT, lift_snd, UnifPre.gFK, ← Category.assoc, e₂]
      exact (Category.assoc _ _ _).trans ((congrArg (jFK (R := V) F ≫ ·) hu).trans (Category.assoc _ _ _).symm)
  have key := gen_unique' hL (u := LB.pullGen U.LG.L _ _ α (RigidNormaliserGenerators.cmp G F))
    (u' := LB.pullGen U.LG.L _ _ u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj G)).left)
    (fun W _ h => by
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      exact congrArg₂ (fun p q => h p ^ ((k * N : ℕ) : ℤ) * h q ^ (-(k : ℤ))) (RigidNormaliserGenerators.cmp_snd G F).symm
        (snd_endK F φ))
    _ e e₁ (surj_GF F hG U) (pullGen_isGen_of_isGen _ _ _ hα _) (pullGen_isGen_of_isGen _ _ _ hu _) (fun z I hI => by
      have c₁ := val_corr hI hc' (𝟙 _)
      have c₂ := val_corr hI hc (jFK (R := V) F)
      rw [val_pull hI, val_rigT _ _ _ _ _ hI, Category.id_comp, Category.id_comp] at c₁
      rw [val_pull hI, val_pull hI, val_pow] at c₂
      rw [val_pull hI, val_pull hI, e₃, e₂]
      refine c₁.trans (Eq.trans ?_ c₂.symm)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [← zpow_natCast, show ((k * n.succ : ℕ) : ℤ) - k = ((k * (n.succ - 1) : ℕ) : ℤ) by
        rw [Nat.succ_sub_one]; push_cast; ring]
      rfl) _ (𝟙 _) y J hJ
  rwa [val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp] at key
end GlobalTheory.RigPullExp
