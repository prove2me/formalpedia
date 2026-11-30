-- Prove2me | solution 1 for GlobalTheory.FrameCompatOfGerms.frTrunc_of_germs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:36:58.499737+00:00
-- url     : https://prove2.me/submissions/1c190299-d1ae-48c8-861a-b49d71e870c4

import Mathlib
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_7b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NilpotentSubOrigin
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_FrameCompatOfGerms_exists_sec_ne_zero
import Theorems.hex_74.hex_cf.Thm_GlobalTheory_FrameCompatOfGerms_val_stalk
import Theorems.hex_a4.hex_1b.Thm_GlobalTheory_FrameCompatOfGerms_eq_one_of_pow
import Theorems.hex_56.hex_de.Thm_GlobalTheory_FrameCompatOfGerms_tr_jQ
import Theorems.hex_fb.hex_de.Thm_GlobalTheory_FrameCompatOfGerms_tr_PP
import Theorems.hex_00.hex_d1.Thm_GlobalTheory_FrameCompatOfGerms_tr_VV
import Theorems.hex_9b.hex_e5.Thm_GlobalTheory_FrameCompatOfGerms_pow_eL_eq
import Theorems.hex_09.hex_40.Thm_GlobalTheory_FrameCompatOfGerms_nilpotent_sub_origin
import Theorems.hex_80.hex_ec.Thm_GlobalTheory_FrameCompatOfGerms_cst_eq
import Theorems.hex_57.hex_c3.Thm_GlobalTheory_FrameCompatOfGerms_mul_div_alg
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_19.hex_0f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_ratio
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_FrameBiextId_PP_gen
import Theorems.hex_ef.hex_68.Thm_GlobalTheory_FrameBiextId_ac_add
import Theorems.hex_81.hex_5c.Thm_GlobalTheory_FrameBiextId_ac_one
import Theorems.hex_9a.hex_8e.Thm_GlobalTheory_FrameBiextId_ac_op
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_FrameBiextId_dict_ad
import Theorems.hex_fa.hex_cd.Thm_GlobalTheory_FrameBiextId_dict_sy
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_87.hex_14.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_first_partial_law
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_88.hex_ab.Thm_GlobalTheory_FrameBiextId_jQ_X
import Theorems.hex_d5.hex_9e.Thm_GlobalTheory_FrameBiextId_op0
import Theorems.hex_30.hex_26.Thm_GlobalTheory_FrameBiextId_psJet_X
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameBiextId_val_peG
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompatOfGerms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d n : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G} {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)}
  {uvec : κ → Fin d → S} {e : ∀ m, FrTyG t x0 d x m} {ph1 ph2 : PS S 3 d} {sy : PS S 2 d} {ad : 𝓞 E → PS S 2 d}
namespace GlobalTheory.FrameCompatOfGerms
theorem _root_.solution [Algebra ℚ S] [IsProper t.G.hom] (hA : RelAmple t.G t.PP.L)
    (hc : IsChartG t x0 d G.F A.act tg uvec x) (hf : IsFrameG t x0 d x G.F A.act ph1 ph2 sy ad e) {wP : PrimTyG t}
    (hg : ∀ (k : ℕ) (F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))), ∃ f, IsGermG t x0 d x A.act e wP k F f) :
    FrTrunc t x0 d x e := by
  have hL := t.PP.isLB
  intro m
  have hφ : ∀ I : ULift.{0} (Finset (Fin 2)), (tr x0 d m 2).left ≫ cφG t ![jptG t x0 d x (m + 1) (0 : Fin 2), jptG t x0 d x (m + 1) (1 : Fin 2)] I =
      cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)] I := fun I => by
    have : (fun i => tr x0 d m 2 ≫ (![jptG t x0 d x (m + 1) (0 : Fin 2), jptG t x0 d x (m + 1) (1 : Fin 2)] :
        Fin 2 → _) i) = ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)] := funext fun i => by
      fin_cases i <;> simp only [PP_gen] <;> exact tr_PP hc.trunc m _
    simp only [cφG, ← Over.comp_left]
    exact congrArg (fun f => Over.Hom.left f) ((psum_hom (preHom (tr x0 d m 2)) _ I.down).trans
      (congrArg (fun f => psum t.G f I.down) this))
  obtain ⟨U, hU⟩ := GermB.exists_ratio _ hL (fun _ _ h => Finset.prod_congr rfl fun I _ => congrArg (h · ^ _) (hφ I))
    (LB.pullGen t.PP.L (cφG t ![jptG t x0 d x (m + 1) (0 : Fin 2), jptG t x0 d x (m + 1) (1 : Fin 2)]) (cε 2)
      (e (m + 1)) (tr x0 d m 2).left) (pullGen_isGen _ _ _ _ (hf.gen (m + 1)) _)
    (φ' := cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (ε' := cε 2) (e m) (hf.gen m)
  obtain ⟨a, ha⟩ : ∃ a, toΓ (Jet S (Fin 2 × Fin d) m) a = U.val := ⟨_, congrArg (fun f => CommRingCat.Hom.hom f U.val)
    (Iso.hom_inv_id (Scheme.ΓSpecIso (CommRingCat.of (Jet S (Fin 2 × Fin d) m))))⟩
  let R : ∀ y : (jOG x0 d m 2).left, Q S d 2 → Q S d 2 → ((jOG x0 d m 2).left.presheaf.stalk y)ˣ :=
    fun y u v => gm (homAt x0 (jQ m ![u, v])).left y ⊤ U
  have hR : ∀ y u v, (R y u v).val = cstHom y (jQ m ![u, v] a) := fun y u v => by
    refine (gs_unit _ y ⊤ trivial U).symm.trans (Eq.trans ?_ ((cst_comp (𝟙 _)
      (jQ m ![u, v] : Jet S (Fin 2 × Fin d) m →+* Jet S (Fin 2 × Fin d) m) y a).trans (cst_eq y _)))
    rw [← ha, Category.id_comp]; rfl
  let σ := fun y : (jOG x0 d m 2).left => Units.map ((tr x0 d m 2).left.stalkMap y).hom.toMonoidHom
  have good : ∀ y J, Good t.PP.L y J → Good t.PP.L ((tr x0 d m 2).left y) fun ψ => J ((tr x0 d m 2).left ≫ ψ) :=
    fun y J hJ ψ => hJ ((tr x0 d m 2).left ≫ ψ)
  have σe : ∀ y J, Good t.PP.L y J → ∀ u v,
      σ y (ee x e ((tr x0 d m 2).left y) (fun ψ => J ((tr x0 d m 2).left ≫ ψ)) u v) = R y u v * ee x e y J u v :=
    fun y J hJ u v => by
      refine (val_stalk _ _ _ hJ).trans (Eq.trans ?_ (hU _ (homAt x0 (jQ m ![u, v])).left y J hJ))
      refine Eq.trans ?_ (val_pull hJ _ _ _).symm
      rw [← Over.comp_left, ← Over.comp_left, tr_jQ]
  have σV : ∀ (y : (jOG x0 d m 2).left) (f : PS S 2 d) (w w'), VV (m + 1) ((tr x0 d m 2).left y) f = Units.val w →
      VV m y f = Units.val w' → σ y w = w' := fun y f w w' h h' =>
    Units.ext ((congrArg ((tr x0 d m 2).left.stalkMap y).hom h.symm).trans ((tr_VV m y f).trans h'))
  have R1 : ∀ y J, Good t.PP.L y J → ∀ u v w, R y (op (FQ G) u v) w = R y u w * R y v w := fun y J hJ u v w => by
    have k := σV y _ _ _ (frame_biext_dictionary_first_partial_law (good y J hJ) hf u v w) (frame_biext_dictionary_first_partial_law hJ hf u v w)
    have c : σ y (cubV t.cub _ (fun ψ => J ((tr x0 d m 2).left ≫ ψ)) (PP (m + 1) x u) (PP (m + 1) x v)
        (PP (m + 1) x w)) = cubV t.cub y J (PP m x u) (PP m x v) (PP m x w) := by
      refine (val_stalk _ _ _ hJ).trans ?_
      rw [← Over.comp_left, comp_lift, comp_lift, tr_PP hc.trunc, tr_PP hc.trunc, tr_PP hc.trunc]; rfl
    rw [map_mul, map_mul, map_mul, map_inv, c, σe y J hJ, σe y J hJ, σe y J hJ] at k
    exact mul_div_alg k
  have R2 : ∀ y J, Good t.PP.L y J → ∀ u v, R y v u = R y u v := fun y J hJ u v => by
    have k := σV y _ _ _ (dict_sy (good y J hJ) hf u v) (dict_sy hJ hf u v)
    rw [map_mul, map_inv, σe y J hJ, σe y J hJ] at k
    have k' := congrArg Additive.ofMul k
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at k' ⊢
    linear_combination (norm := abel) k'
  have R3 : ∀ y J, Good t.PP.L y J → ∀ b u v, R y (ac (AQ A b) u) v = R y u (ac (AQ A (H.bar b)) v) :=
    fun y J hJ b u v => by
      obtain ⟨wL, -, hw⟩ := hf.ad b
      obtain ⟨U₀, p₀, q₀⟩ := hw m
      obtain ⟨U₁, p₁, q₁⟩ := hw (m + 1)
      have k := σV y _ _ _ (dict_ad (good y J hJ) b wL U₁ p₁ q₁ u v) (dict_ad hJ b wL U₀ p₀ q₀ u v)
      have c : σ y (val₂ wL _ (fun ψ => J ((tr x0 d m 2).left ≫ ψ)) (PP (m + 1) x u) (PP (m + 1) x v)) =
          val₂ wL y J (PP m x u) (PP m x v) := by
        refine (val_stalk _ _ _ hJ).trans ?_
        rw [← Over.comp_left, comp_lift, tr_PP hc.trunc, tr_PP hc.trunc]; rfl
      rw [map_mul, map_mul, map_inv, c, σe y J hJ, σe y J hJ] at k
      have k' := congrArg Additive.ofMul k
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv] at k' ⊢
      linear_combination (norm := abel) k'
  have a0 : jQ m ![(0 : Q S d 2), 0] a = 1 := cst_ext fun y => by
    choose J hJ using fun ψ : (jOG x0 d m 2).left ⟶ t.G.left => exists_chart hL (ψ y)
    have k := R1 y J hJ 0 0 0
    rw [op0] at k
    rw [cst_eq, cst_eq, map_one, ← hR, left_eq_mul.1 k, Units.val_one]
  have nil : ∀ y u v, IsNilpotent ((R y u v).val - 1) := fun y u v => by
    have := ((nilpotent_sub_origin m a).map (jQ m ![u, v])).map (cstHom (V := Jet S (Fin 2 × Fin d) m) y)
    rwa [a0, map_sub, map_sub, map_one, map_one, ← hR] at this
  have vL : ∀ {m : ℕ} (y : (jOG x0 d m 2).left) J, Good t.PP.L y J → ∀ u : Q S d 2,
      val (eLG t x0 d x A.act e wP m) (homAt x0 (jQ m ![u])).left y J =
        val wP (PP m x u).left y J * ee x e y J u (ac (AQ A H.w0) u) := fun {m} y J hJ u => by
    have e₀ := val_peG x hJ e ![u] ![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d m ![0] (A.act H.w0 j)]
      (gen 0) (ac (AQ A H.w0) (gen 0)) (by rintro ⟨l, j⟩; fin_cases l; exacts [hX 0 j, FrameBiextId.hA _ 0 j])
      (by rintro ⟨l, j⟩; fin_cases l
          exacts [MvPolynomial.constantCoeff_X _ _, (FBIdPh.cc_psIn d m _ _).trans (A.const _ j)])
    rw [sq_ac, sq_gen] at e₀
    exact (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_pull hJ _ _ _) e₀)
  have R4 : ∀ y J, Good t.PP.L y J → ∀ u, R y u (ac (AQ A H.w0) u) = 1 := fun y J hJ u => by
    obtain ⟨k, hk, F, hF⟩ := exists_sec_ne_zero hL hA x0
      ((((homAt x0 (jQ m ![u])).left ≫ (ptSecT t.G (x m)).left) ≫ (jBaseG x0 d m 1 ▷ t.G).left) y)
    obtain ⟨f, hf⟩ := hg k F
    have p := pow_eL_eq hc.trunc hf m _ hJ hF
    have q := congrArg (σ y) (vL _ _ (good y J hJ) u)
    rw [map_mul, σe y J hJ] at q
    have q₁ := (val_stalk _ _ _ hJ).symm.trans (q.trans (congrArg (· * _) (val_stalk _ _ _ hJ)))
    rw [← Over.comp_left, ← Over.comp_left, tr_jQ, tr_PP hc.trunc, Over.comp_left] at q₁
    rw [q₁, vL y J hJ u, mul_left_comm, mul_pow, mul_eq_right] at p
    refine Units.ext (eq_one_of_pow (k := k) ?_ (nil y _ _) (congrArg Units.val p))
    have := (IsUnit.mk0 (k : ℚ) (by exact_mod_cast hk.ne')).map ((cstHom (V := Jet S (Fin 2 × Fin d) m) y).comp
      ((algebraMap S _).comp (algebraMap ℚ S)))
    rwa [map_natCast] at this
  refine corr_of_val hL fun y J hJ => ?_
  have R5 : ∀ u v, R y u v = 1 := fun u v => by
    have k := R4 y J hJ (op (FQ G) u v)
    rw [ac_op, R1 y J hJ, R2 y J hJ _ u, R2 y J hJ _ v, R1 y J hJ, R1 y J hJ, R2 y J hJ u (ac _ u), R4 y J hJ,
      R2 y J hJ v (ac _ v), R4 y J hJ, _root_.one_mul, _root_.mul_one, R3 y J hJ H.w0 u v, R2 y J hJ _ u,
      ← R1 y J hJ, ← ac_add, HostModel.cmHost_bar_halfIntegerGenerator, add_sub_cancel, ac_one] at k
    rw [R2 y J hJ, k]
  have hid : (homAt x0 (jQ m ![(gen 0 : Q S d 2), gen 1])).left = 𝟙 _ := by
    have : jQ m ![(gen 0 : Q S d 2), gen 1] = AlgHom.id S _ := jet_hom_ext fun s => by
      obtain ⟨i, j⟩ := s
      rw [jQ_X]
      fin_cases i <;> exact psJet_X m _
    rw [this]; exact Spec.map_id _
  have k := R5 (gen 0) (gen 1)
  simp only [R, hid] at k
  exact (hU _ (𝟙 _) y J hJ).trans ((congrArg (· * _) k).trans (_root_.one_mul _))
end GlobalTheory.FrameCompatOfGerms
