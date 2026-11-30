-- Prove2me | solution 1 for GlobalTheory.ChartField.exists_jRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:32.362143+00:00
-- url     : https://prove2.me/submissions/7c1f3fd4-cf3e-4ab4-b3ab-c4aef327d22b

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
import Theorems.hex_f7.hex_af.Thm_GlobalTheory_ChartField_germ_val
import Theorems.hex_43.hex_b2.Thm_GlobalTheory_ChartField_exists_ratio
import Theorems.hex_3b.hex_12.Thm_GlobalTheory_ChartField_jeq_of_VV
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_19.hex_0f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_ratio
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
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_FrameBiextId_op_val
import Theorems.hex_4b.hex_be.Thm_GlobalTheory_FrameBiextId_sb_gen
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_FrameRatioAdj_ac_ac
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_FrameRatioAdj_formalSeriesValueAtTwoPoints_zero_zero
import Theorems.hex_20.hex_82.Thm_GlobalTheory_RatioPh1_ac_op_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.ChartField
variable {S : Type} [CommRing S] {d : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {x0 : Sp S ⟶ X0} {x x' : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.ChartField
theorem _root_.solution [StarRing (𝓞 E)] (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    (hs : Function.Surjective (t.G ⊗ t.G).hom.appTop.hom) (B B' : FB S d (𝓞 E)) {κ : Type} [Fintype κ]
    {tg tg' : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uv uv' : κ → Fin d → S}
    (hc : IsChartG t x0 d B.G.F B.A.act tg uv x) (hc' : IsChartG t x0 d B'.G.F B'.A.act tg' uv' x')
    {e : ∀ m, FrTyG t x0 d x m} {e' : ∀ m, FrTyG t x0 d x' m}
    (hf : IsFrameG t x0 d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e)
    (hf' : IsFrameG t x0 d x' B'.G.F B'.A.act B'.ph1 B'.ph2 B'.sy B'.ad e')
    (Φ Ψ : Q S d 1) (hinv : IsInvPair Φ.1 Ψ.1) (hco : ∀ m n (u : Q S d n), PP m x' u = PP m x (ac Φ u))
    (hl : ∀ i, B'.G.F i = transF B.G.F Φ.1 Ψ.1 i) (hact : ∀ a, B'.A.act a = comp1 Ψ.1 (comp1 (B.A.act a) Φ.1))
    (wP : PrimTyG t) (m : ℕ) :
    ∃ ε : PS S 2 d, JRel m B B' Φ.1 Ψ.1 ε ∧
      ∀ (k : ℕ) (F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))) (f f' : PS S 1 d),
        IsGermG t x0 d x B.A.act e wP k F f → IsGermG t x0 d x' B'.A.act e' wP k F f' →
        JEq m (ev ![Φ.1] f) (f' * ev (n := 1) ![pt S d 0, comp1 (B'.A.act H.w0) (pt S d 0)] ε ^ k) := by
  obtain ⟨ε, hε, hE⟩ := exists_ratio Φ hco e e' hf.gen hf'.gen m
  have hΦΨ : ac Φ Ψ = gen 0 := Subtype.ext ((ac_val Φ Ψ).trans hinv.2.2.1)
  have hA : ∀ (b : 𝓞 E) {n} (u : Q S d n), ac Φ (ac (AQ B'.A b) u) = ac (AQ B.A b) (ac Φ u) := fun b n u => by
    have : AQ B'.A b = ac Ψ (ac (AQ B.A b) Φ) := Subtype.ext (by rw [ac_val, ac_val]; exact hact b)
    rw [this, FrameRatioAdj.ac_ac, FrameRatioAdj.ac_ac, ← FrameRatioAdj.ac_ac Φ Ψ, hΦΨ]
    exact sq_gen _ _
  have g2 : ∀ f : PS S 2 d, ev (n := 2) ![pt S d 0, pt S d 1] f = f := fun f =>
    (formalSeriesValueAtTwoPoints_eq_ev f (gen 0) (gen 1)).symm.trans (formalSeriesValueAtTwoPoints_genericPoints f)
  refine ⟨ε, ⟨hinv, hε, hl, hact, ?_, ?_, ?_, fun a => ?_⟩, fun k F f f' hg hg' => ?_⟩
  · have := jeq_of_VV t x0 (m := m)
      (f := E3 B'.ph1 (gen 0 : Q S d 3) (gen 1) (gen 2) * E2 ε (op (FQ B'.G) (gen 0) (gen 1)) (gen 2))
      (g := E3 B.ph1 (ac Φ (gen 0 : Q S d 3)) (ac Φ (gen 1)) (ac Φ (gen 2)) *
        (E2 ε (gen 0) (gen 2) * E2 ε (gen 1) (gen 2))) fun y J hJ => by
      simp only [VV_mul, frame_biext_dictionary_first_partial_law hJ hf, frame_biext_dictionary_first_partial_law hJ hf', hE _ y J hJ, ← Units.val_mul, hco,
        RatioPh1.ac_op_trans Φ Ψ hinv.2.2.1 hl]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [formalSeriesValueAtThreePoints_genericPoints] at this
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val] using this
  · have := jeq_of_VV t x0 (m := m)
      (f := E3 B'.ph2 (gen 0 : Q S d 3) (gen 1) (gen 2) * E2 ε (gen 0) (op (FQ B'.G) (gen 1) (gen 2)))
      (g := E3 B.ph2 (ac Φ (gen 0 : Q S d 3)) (ac Φ (gen 1)) (ac Φ (gen 2)) *
        (E2 ε (gen 0) (gen 1) * E2 ε (gen 0) (gen 2))) fun y J hJ => by
      simp only [VV_mul, frame_biext_dictionary_second_partial_law hJ hf, frame_biext_dictionary_second_partial_law hJ hf', hE _ y J hJ, ← Units.val_mul, hco,
        RatioPh1.ac_op_trans Φ Ψ hinv.2.2.1 hl]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [formalSeriesValueAtThreePoints_genericPoints] at this
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val] using this
  · have := jeq_of_VV t x0 (m := m) (f := E2 B'.sy (gen 0 : Q S d 2) (gen 1) * E2 ε (gen 0) (gen 1))
      (g := E2 B.sy (ac Φ (gen 0 : Q S d 2)) (ac Φ (gen 1)) * E2 ε (gen 1) (gen 0)) fun y J hJ => by
      simp only [VV_mul, dict_sy hJ hf, dict_sy hJ hf', hE _ y J hJ, ← Units.val_mul]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [formalSeriesValueAtTwoPoints_genericPoints, formalSeriesValueAtTwoPoints_genericPoints, formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtTwoPoints_eq_ev, ac_val, ac_val] at this
    exact this
  · obtain ⟨w, hw, hU⟩ := hf.ad a
    obtain ⟨w', hw', hU'⟩ := hf'.ad a
    obtain ⟨U, h₁, h₂⟩ := hU m
    obtain ⟨U', h₁', h₂'⟩ := hU' m
    obtain ⟨c₀, hc₀⟩ := exists_const t.PP.L t.PP.isLB (t.G ⊗ t.G).hom hs
      (LB.mulGen t.PP.L _ _ _ _ w' (LB.invGen t.PP.L _ _ w))
      (mulGen_isGen _ _ _ _ _ _ _ hw' (invGen_isGen _ _ _ _ hw)) (fun U _ h => by
        rw [Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv_cancel])
    have := jeq_of_VV t x0 (m := m)
      (f := E2 (B'.ad a) (gen 0 : Q S d 2) (gen 1) * E2 ε (gen 0) (ac (AQ B'.A (H.bar a)) (gen 1)))
      (g := E2 (B.ad a) (ac Φ (gen 0)) (ac Φ (gen 1)) * E2 ε (ac (AQ B'.A a) (gen 0)) (gen 1)) fun y J hJ => by
      have dA := dict_ad (A := B.A) (ad := B.ad) hJ a w U h₁ h₂
      have dB := dict_ad (A := B'.A) (ad := B'.ad) hJ a w' U' h₁' h₂'
      have k : ∀ p q : jOG x0 d m 2 ⟶ t.G, (val₂ w' y J p q * (val₂ w y J p q)⁻¹).val =
          gs (jOG x0 d m 2).hom y ⊤ c₀ := fun p q => by
        have := hc₀ _ (lift p q).left y J hJ
        rw [val_mul hJ, val_inv, Over.w] at this
        exact this
      have a₀ := dA 0 0
      have b₀ := dB 0 0
      rw [FrameRatioAdj.formalSeriesValueAtTwoPoints_zero_zero _ (B.adjoint_zero_fst a), VV_one, ac0, ac0, mul_inv_cancel_right, PP_zero hc] at a₀
      rw [FrameRatioAdj.formalSeriesValueAtTwoPoints_zero_zero _ (B'.adjoint_zero_fst a), VV_one, ac0, ac0, mul_inv_cancel_right, PP_zero hc'] at b₀
      have k₁ := Units.ext ((k (PP m x (ac Φ (gen 0))) (PP m x (ac Φ (gen 1)))).trans (k 1 1).symm)
      rw [Units.ext a₀.symm (v := 1), Units.ext b₀.symm (v := 1), mul_inv_cancel, mul_inv_eq_one] at k₁
      simp only [VV_mul, dA, dB, hE _ y J hJ, hA, hco, k₁, ← Units.val_mul]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [hstar a]
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, ac_val, gen_val, g2] using this
  · have := jeq_of_VV t x0 (m := m) (f := sb ![ac Φ (gen 0 : Q S d 1)] f)
      (g := sb ![(gen 0 : Q S d 1)] f' * E2 ε (gen 0) (ac (AQ B'.A H.w0) (gen 0)) ^ k) fun y J hJ => by
      have v := germ_val B.A hg hJ (ac Φ (gen 0))
      have v' := germ_val B'.A hg' hJ (gen 0)
      rw [hco, v] at v'
      have hp : ∀ (g : PS S 1 d) (k : ℕ), VV m y (g ^ k) = VV m y g ^ k := fun g k => by
        induction k with
        | zero => rw [pow_zero, pow_zero, VV_one]
        | succ k ih => rw [pow_succ, pow_succ, VV_mul, ih]
      rw [VV_mul, hp, hE _ y J hJ, hA, ← Units.val_pow_eq_pow_val, (Units.eq_mul_inv_iff_mul_eq _).2 v', _root_.mul_assoc,
        ← Units.val_mul]
      congr 2
      rw [← inv_pow, ← mul_pow]
      congr 1
      refine Additive.ofMul.injective ?_
      simp only [ofMul_mul, ofMul_inv]
      abel
    have e1 : ac Φ (gen 0 : Q S d 1) = Φ := Subtype.ext (funext fun i =>
      (congrArg (sb · (Φ.1 i)) (funext fun j => by fin_cases j; rfl)).trans (sb_gen _))
    have e2 : sb ![(gen 0 : Q S d 1)] f' = f' := (congrArg (sb · f') (funext fun j => by fin_cases j; rfl)).trans (sb_gen _)
    have e3 : sb ![Φ] f = ev ![Φ.1] f := (sb_apply _ _).trans (congrArg (ev · f) (funext fun j => by fin_cases j; rfl))
    rw [e1, e2, e3, formalSeriesValueAtTwoPoints_eq_ev, ac_val, gen_val] at this
    exact this
end GlobalTheory.ChartField
