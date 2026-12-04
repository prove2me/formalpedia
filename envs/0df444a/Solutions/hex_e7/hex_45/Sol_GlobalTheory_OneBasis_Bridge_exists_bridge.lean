-- Prove2me | solution 1 for GlobalTheory.OneBasis.Bridge.exists_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:19:11.100331+00:00
-- url     : https://prove2.me/submissions/3eb9f11d-4579-432b-869a-b2d401dffc84

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSection
import Theorems.hex_fe.hex_40.Thm_GlobalTheory_OneBasis_Bridge_exists_iso_section
import Theorems.hex_54.hex_1f.Thm_GlobalTheory_OneBasis_Bridge_pmaps_of_val
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_f0.hex_16.Thm_GlobalTheory_OneBasis_Bridge_exists_expandsG
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_ConstFam_exists_gen_through
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_a0.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pmaps_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Bridge
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
namespace GlobalTheory.OneBasis.Bridge
theorem _root_.solution : ∀ (Z : Scheme.{0}) (G₀ : Over Z) [GrpObj G₀] (L₀ : LB G₀.left), L₀.IsLB → ∀ (ρ₀ : LB.Gen (L₀.pull (eSec G₀))), ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (χ : Sp R ⟶ Z) (Φ : G.left ⟶ G₀.left) (ω : LB.Iso U.LG.L (L₀.pull Φ)), RigPull G G₀ χ Φ ω U.LG.rig ρ₀ → ∃ (φ : A.A.left ⟶ G₀.left) (w : LB.Iso A.L (L₀.pull φ)) (ρ : LB.Gen (A.L.pull (eSec A.A))) (w₀ : W0 U), RigPull A.A G₀ (jK R ≫ χ) φ w ρ ρ₀ ∧ NormW U w₀ ρ ∧ ∀ (k r : ℕ) (σ : Fin r → H0 U.LG.L k), IsBasisH σ → ∃ b : Fin r → LB.Sec (LPow G₀ L₀ (k : ℤ) (Over.mk χ)), BasisAlong G₀ L₀ k (𝟙 _) b ∧ ∀ (i : Fin r) (F : Type) [Field F] [Algebra (FractionRing R) F] (f : ∀ α, D.toPre.SecB k α) (s : Fam D.toPre F k) (t : SecA A F k), (∀ e, U.ExpandsAt e k (σ i) f) → GlobalTheory.ZH.FamOf D.toPre F f s → Thru w k (T' := TFK (R := R) F) (T := Over.mk χ) (jFK (R := R) F ≫ jK R) (b i) t → U.ExpandsF F k w₀ t s := by
  intro Z G₀ _ L₀ hL₀ ρ₀ R _ _ I D A G _ _ U χ Φ ω ⟨gp, hω, _, hρ⟩
  obtain ⟨w₀, hw₀⟩ := U.ext
  have := U.gen_hom
  have hg : U.gen.inv.left ≫ U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.inv_hom_id, Over.id_left]
  have hg' : U.gen.hom.left ≫ U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, U.gen.hom_inv_id, Over.id_left]
  have : IsMonHom U.gen.symm.hom := inferInstanceAs (IsMonHom U.gen.inv)
  have gi : IsGrpPullback A.A ((Over.pullback (jK R)).obj G) (𝟙 _) U.gen.inv.left := isGrpPullback_of_iso U.gen.symm
  have gψ : IsGrpPullback A.A G (jK R) (U.gen.inv.left ≫ pullback.fst G.hom (jK R)) :=
    (gi.comp (isGrpPullback_pullback G (jK R))).congr (Category.id_comp _) rfl
  have ei : eSec A.A ≫ U.gen.inv.left = eSec ((Over.pullback (jK R)).obj G) :=
    (GlobalTheory.PolBaseChange.eSec_comm gi).trans (Category.id_comp _)
  have eψ := GlobalTheory.PolBaseChange.eSec_comm gψ
  obtain ⟨w₁, hw₁, Hw₁⟩ := exists_iso_section w₀ hw₀ U.gen.inv.left hg
  obtain ⟨ρ, hρ₁, Hρ⟩ := exists_gen_through (K := PUnit) (φ' := fun _ => eSec A.A) (φ := fun _ => eSec G)
    (ε := fun _ => 1) (h := jK R) ((isGen_iff w₁).2 hw₁) U.LG.isLB A.isLB (fun _ => eψ) U.LG.rig U.LG.rigGen
  obtain ⟨w, T⟩ := exists_comp U.LG.isLB ω w₁ ((isGen_iff ω).1 hω) hw₁ hL₀ A.isLB
  refine ⟨_, w, ρ, w₀, ⟨gψ.comp gp, (isGen_iff w).2 (T.pgen_comp U.LG.isLB ((isGen_iff ω).1 hω) hw₁), hρ₁,
    T.pmaps_comp U.LG.isLB (fun _ => eψ) hρ (pmaps_of_val U.LG.isLB A.isLB (fun _ => eψ) Hρ)⟩,
    ⟨hw₀, hρ₁, fun z JA JG hA hG => ?_⟩, fun k r σ hσ => ?_⟩
  · have a := Hρ _ (𝟙 _) z JG JA hG hA
    rw [Fintype.prod_unique, zpow_one, Category.id_comp, Category.id_comp] at a
    have c := Hw₁ _ (eSec A.A) z _ _ (hG (eSec A.A ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R))) (hA (eSec A.A))
    refine Eq.trans (congrArg (· * _) ?_) a.symm
    refine Eq.trans ?_ c.symm
    rw [eψ, ei]
    rfl
  · obtain ⟨g, b, g₁, g₂, hb, Hb⟩ := exists_basis hL₀ U.LG.isLB gp.1 hω σ hσ
    refine ⟨b, hb, fun i F _ _ f s t hE hs ht => ?_⟩
    obtain ⟨σ', h₁, h₂⟩ := exists_expandsG U F k (σ i) f hE s hs
    have m₁ : (U.genF F).left ≫ (fst (TFK (R := R) F) A.A).left =
        (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left := by
      rw [← Over.comp_left, lift_fst]
    have m₂ : (U.genF F).left ≫ (snd (TFK (R := R) F) A.A).left =
        (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left := by
      rw [← Over.comp_left, lift_snd, Over.comp_left]
    have m₃ : ((snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left) ≫ U.gen.inv.left =
        (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left := by rw [Category.assoc, hg', Category.comp_id]
    have m₄ : ((snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left) ≫ U.gen.inv.left ≫
        pullback.fst G.hom (jK R) = UnifPre.gFK (G := G) F := by rw [← Category.assoc, m₃]
    refine ⟨σ', GlobalTheory.BoxExpansion.isoRel_of_val A.isLB U.LG.isLB m₂ (Category.id_comp _) fun y JA JG hA hG => ?_, h₁⟩
    obtain ⟨J, hJ⟩ := exists_good' hL₀ y
    have a := ht _ (U.genF F).left (UnifPre.gFK (G := G) F ≫ g) (by
      rw [Category.assoc, g₁, ← Category.assoc (U.genF F).left, m₁, Category.assoc, pullback.condition,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ jK R) ((Over.w (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G))).trans
        (Over.w (fst (TFK (R := R) F) ((Over.pullback (jK R)).obj G))).symm)) (by
      rw [Category.assoc, g₂, ← Category.assoc (U.genF F).left, m₂, ← m₄]
      simp only [Category.assoc]) y J JA hJ hA
    rw [Hb i _ _ y J JG hJ hG, m₂] at a
    generalize hm : (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left = m at a m₃ m₄ ⊢
    have p₁ : (U.gen.inv.left ≫ pullback.fst G.hom (jK R)) (m y) ∈ U.LG.L.U (JG (UnifPre.gFK (G := G) F)) := by
      have := hG (UnifPre.gFK (G := G) F)
      rw [← m₄] at this ⊢
      exact this
    have c := T _ m y _ _ _ (hJ (m ≫ (U.gen.inv.left ≫ pullback.fst G.hom (jK R)) ≫ Φ)) p₁ (hA m)
    rw [Hw₁ _ m y _ _ p₁ (hA m), m₃, m₄] at c
    have d : wVal w y J JA m = wVal ω y J JG (UnifPre.gFK (G := G) F) * _ :=
      c.trans (congrArg (· * _) (by rw [wVal, ← Category.assoc m, m₄]))
    rw [d, Units.val_mul, mul_pow, _root_.mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_right_inj,
      ← Units.val_pow_eq_pow_val] at a
    exact (h₂ y JG hG).trans a
end GlobalTheory.OneBasis.Bridge
