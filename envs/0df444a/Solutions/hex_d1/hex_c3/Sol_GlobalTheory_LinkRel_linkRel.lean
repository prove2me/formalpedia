-- Prove2me | solution 1 for GlobalTheory.LinkRel.linkRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:17.714909+00:00
-- url     : https://prove2.me/submissions/ccc175d3-7ab4-428d-b977-7d9406a5dcd0

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_LinkRel_ee_eps
import Theorems.hex_9d.hex_86.Thm_GlobalTheory_LinkRel_cub_ser
import Theorems.hex_73.hex_4f.Thm_GlobalTheory_LinkRel_two_ser
import Theorems.hex_1f.hex_3a.Thm_GlobalTheory_LinkRel_VV_ext_pref
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_LinkRel_prod_ad
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_12.hex_59.Thm_GlobalTheory_FrameBiextId_PP_zero
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_FrameBiextId_VV_mul
import Theorems.hex_7b.hex_ba.Thm_GlobalTheory_FrameBiextId_VV_one
import Theorems.hex_a7.hex_34.Thm_GlobalTheory_FrameBiextId_ac0
import Theorems.hex_86.hex_75.Thm_GlobalTheory_FrameBiextId_ac_val
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_FrameBiextId_dict_ad
import Theorems.hex_fa.hex_cd.Thm_GlobalTheory_FrameBiextId_dict_sy
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_0f.hex_e8.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_genericPoints
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_55.hex_9b.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtTwoPoints_genericPoints
import Theorems.hex_87.hex_14.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_first_partial_law
import Theorems.hex_17.hex_16.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_second_partial_law
import Theorems.hex_a0.hex_e2.Thm_GlobalTheory_FrameBiextId_gen_val
import Theorems.hex_d5.hex_9e.Thm_GlobalTheory_FrameBiextId_op0
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_FrameBiextId_op_val
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_a5.hex_21.Thm_GlobalTheory_JetRoad_jetRoad
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_86.hex_88.Thm_GlobalTheory_LinkLaw_linkLaw
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_f8.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LinkRel
variable {V : Type} [CommRing V]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {t : SAB H (Sp V)} {d : ℕ}
  {xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {j : t.PP.L.ι}
namespace GlobalTheory.LinkRel
theorem _root_.solution : LinkRelSt := by
  intro E _ _ _ H V _ _ t hs d BT tg xT eT wPT hc hf hP x hx hM j hj u hu B hB ε hε
  letI := H.starRing
  obtain ⟨hlaw, hact⟩ := LinkLaw.linkLaw E H V t d BT tg xT eT wPT hc hf hP x hx hM
  obtain ⟨-, -, hL, hMp, -⟩ := JetRoad.jetRoad
  have R := JetSer.Related.refl B
  have eF : BT.G.F = B.G.F := (hL V t.G d x hx).2 _ _ hlaw hB.law
  have eA : ∀ a, BT.A.act a = B.A.act a := fun a => by
    have := t.act.hom a
    exact (hMp V t.G t.G d x x hx hx (t.act.act a) (IsMonHom.one_hom _)).unique (hact a) (hB.map a)
  have c : ∀ {n : ℕ} (i : Fin n), comp1 (pt V (n := 1) d 0) (pt V (n := n) d i) = pt V d i :=
    fun i => TB.WickVanishing.gt_comp1_pt _ (TB.WickVanishing.gp_pt i)
  have hE : ∀ {n m : ℕ} {y : (jOG (𝟙 (Sp V)) d m n).left} {J}, Pref t.PP.L j y J → ∀ p q : Q V d n,
      VV m y (E2 ε p q) = (ee xT eT y J p q).val := fun hJ p q => ee_eps hc.zero hj hε hJ p q
  have g2 : ∀ f : PS V 2 d, ev (n := 2) ![pt V d 0, pt V d 1] f = f := fun f =>
    (formalSeriesValueAtTwoPoints_eq_ev f (gen 0) (gen 1)).symm.trans (formalSeriesValueAtTwoPoints_genericPoints f)
  have g3 : ∀ f : PS V 3 d, ev (n := 3) ![pt V d 0, pt V d 1, pt V d 2] f = f := fun f =>
    (formalSeriesValueAtThreePoints_eq_ev f (gen 0) (gen 1) (gen 2)).symm.trans (formalSeriesValueAtThreePoints_genericPoints f)
  have z2 : ∀ {n : ℕ} (f : PS V 2 d), ev (n := 1) ![0, pt V d 0] f = 1 → E2 f (0 : Q V d n) 0 = 1 := by
    intro n f h
    have := congrArg (sb (![0] : Fin 1 → Q V d n)) ((formalSeriesValueAtTwoPoints_eq_ev f 0 (gen 0)).trans h)
    rwa [formalPointSubstitutionSeries_valueAtTwoPoints, map_zero, sq_gen, map_one] at this
  refine ⟨R.inv, ?_, ?_, fun i => (congrFun eF i).trans (R.law i), fun a => (eA a).trans (R.act a), ?_, ?_, ?_,
    fun a => ?_⟩
  · have z : E3 BT.ph1 (0 : Q V d 1) 0 (gen 0) = 1 := by
      have := congrArg (sb (![0, gen 0] : Fin 2 → Q V d 1)) ((formalSeriesValueAtThreePoints_eq_ev BT.ph1 0 (gen 0) (gen 1)).trans BT.cocycleLeft_zero_fst)
      rwa [formalPointSubstitutionSeries_valueAtThreePoints, map_zero, sq_gen, sq_gen, map_one] at this
    refine (formalSeriesValueAtTwoPoints_eq_ev ε 0 (gen 0)).symm.trans (VV_ext_pref j fun m y J hJ => ?_)
    have k := frame_biext_dictionary_first_partial_law hJ.1 hf (0 : Q V d 1) 0 (gen 0)
    rw [z, op0, PP_zero hc, (isCub_cubV t.cub hJ.1).face, _root_.one_mul, inv_mul_cancel, _root_.one_mul] at k
    rw [hE hJ, k]
  · have z : E3 BT.ph2 (gen 0 : Q V d 1) 0 0 = 1 := by
      have := congrArg (sb (![gen 0, 0] : Fin 2 → Q V d 1)) ((formalSeriesValueAtThreePoints_eq_ev BT.ph2 (gen 0) 0 (gen 1)).trans BT.cocycleRight_zero_snd)
      rwa [formalPointSubstitutionSeries_valueAtThreePoints, map_zero, sq_gen, sq_gen, map_one] at this
    refine (formalSeriesValueAtTwoPoints_eq_ev ε (gen 0) 0).symm.trans (VV_ext_pref j fun m y J hJ => ?_)
    have k := frame_biext_dictionary_second_partial_law hJ.1 hf (gen 0 : Q V d 1) 0 0
    rw [z, op0, PP_zero hc, (isCub_cubV t.cub hJ.1).face₂, _root_.one_mul, inv_mul_cancel, _root_.one_mul] at k
    rw [hE hJ, k]
  · have : E3 BT.ph1 (gen 0 : Q V d 3) (gen 1) (gen 2) * E2 ε (op (FQ BT.G) (gen 0) (gen 1)) (gen 2) =
        E3 B.ph1 (gen 0) (gen 1) (gen 2) * (E2 ε (gen 0) (gen 2) * E2 ε (gen 1) (gen 2)) :=
      VV_ext_pref j fun m y J hJ => by
        simp only [VV_mul, frame_biext_dictionary_first_partial_law hJ.1 hf, hE hJ, cub_ser hM hB.ph1 hJ, ← Units.val_mul]
        refine congrArg Units.val (Additive.ofMul.injective ?_)
        simp only [ofMul_mul, ofMul_inv]
        abel
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, gen_val, c, g3] using this
  · have : E3 BT.ph2 (gen 0 : Q V d 3) (gen 1) (gen 2) * E2 ε (gen 0) (op (FQ BT.G) (gen 1) (gen 2)) =
        E3 B.ph1 (gen 0) (gen 1) (gen 2) * (E2 ε (gen 0) (gen 1) * E2 ε (gen 0) (gen 2)) :=
      VV_ext_pref j fun m y J hJ => by
        simp only [VV_mul, frame_biext_dictionary_second_partial_law hJ.1 hf, hE hJ, cub_ser hM hB.ph1 hJ, ← Units.val_mul]
        refine congrArg Units.val (Additive.ofMul.injective ?_)
        simp only [ofMul_mul, ofMul_inv]
        abel
    rw [hB.ph2]
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, gen_val, c, g3] using this
  · have : E2 BT.sy (gen 0 : Q V d 2) (gen 1) * E2 ε (gen 0) (gen 1) = E2 ε (gen 1) (gen 0) :=
      VV_ext_pref j fun m y J hJ => by
        simp only [VV_mul, dict_sy hJ.1 hf, hE hJ, ← Units.val_mul, inv_mul_cancel_right]
    rw [hB.sy, ev_one, _root_.one_mul]
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, gen_val, g2] using this
  · obtain ⟨wL, hw, hU⟩ := hf.ad a
    obtain ⟨c₀, hc₀⟩ := exists_const t.PP.L t.PP.isLB (t.G ⊗ t.G).hom hs
      (LB.mulGen t.PP.L _ _ _ _ wL (u a)) (mulGen_isGen _ _ _ _ _ _ _ hw (hu a).1) (prod_ad a)
    have : E2 (BT.ad a) (gen 0 : Q V d 2) (gen 1) * E2 ε (gen 0) (ac (AQ BT.A (star a)) (gen 1)) =
        E2 (B.ad a) (gen 0) (gen 1) * E2 ε (ac (AQ BT.A a) (gen 0)) (gen 1) :=
      VV_ext_pref j fun m y J hJ => by
        obtain ⟨U, h₁, h₂⟩ := hU m
        have dA : ∀ p q : Q V d 2, VV m y (E2 (BT.ad a) p q) = (val₂ wL y J (PP m xT p) (PP m xT q) *
            ee xT eT y J (ac (AQ BT.A a) p) q * (ee xT eT y J p (ac (AQ BT.A (star a)) q))⁻¹).val :=
          dict_ad hJ.1 a wL U h₁ h₂
        have dB := two_ser hM (u a) (hB.ad a) hJ
        have k : ∀ p q : jOG (𝟙 (Sp V)) d m 2 ⟶ t.G, (val₂ wL y J p q * val₂ (u a) y J p q).val =
            gs (jOG (𝟙 (Sp V)) d m 2).hom y ⊤ c₀ := fun p q => by
          have := hc₀ _ (lift p q).left y J hJ.1
          rw [val_mul hJ.1, Over.w] at this
          exact this
        have a₀ := dA 0 0
        have b₀ := dB 0 0
        rw [z2 _ (BT.adjoint_zero_fst a), VV_one, ac0, ac0, mul_inv_cancel_right] at a₀
        rw [z2 _ (B.adjoint_zero_fst a), VV_one] at b₀
        have k₁ := Units.ext ((k (PP m xT (gen 0)) (PP m xT (gen 1))).trans (k (PP m xT 0) (PP m xT 0)).symm)
        rw [Units.ext a₀.symm (v := 1), inv_eq_one.1 (Units.ext b₀.symm (v := 1)), _root_.mul_one] at k₁
        simp only [VV_mul, dA, dB, hE hJ, ← Units.val_mul, inv_mul_cancel_right, eq_inv_of_mul_eq_one_left k₁]
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, ac_val, gen_val, c, g2] using this
end GlobalTheory.LinkRel
