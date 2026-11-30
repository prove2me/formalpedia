-- Prove2me | solution 1 for GlobalTheory.NormFrame.frameOK_of_isNormUn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:48:35.350623+00:00
-- url     : https://prove2.me/submissions/49201985-1594-471b-92a4-f78e60c00fa2

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermEqOfNormalised
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormalisedPointsSatisfySingleFrame
import Theorems.hex_86.hex_25.Thm_GlobalTheory_NormFrame_cancel_entire
import Theorems.hex_bf.hex_4e.Thm_GlobalTheory_NormFrame_norm_sq_scalar
import Theorems.hex_45.hex_1c.Thm_GlobalTheory_NormFrame_period_bas
import Theorems.hex_35.hex_7b.Thm_GlobalTheory_NormFrame_ex_add_period
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_cf.hex_b1.Thm_GlobalTheory_RiemannForm_herm_eq_of_normalised
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_ThetaAH_exp_mul_thetaChar_automorphy
import Theorems.hex_8c.hex_29.Thm_GlobalTheory_ThetaHalf_thetaChar_holomorphic_ne_zero
import Theorems.hex_33.hex_9a.Thm_GlobalTheory_ThetaMean_exists_fundamentalDomain_mean_norm_sq_thetaChar
import Theorems.hex_db.hex_27.Thm_GlobalTheory_UnitDet_det_eq_prod
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.NormFrame
set_option maxHeartbeats 1600000
namespace GlobalTheory.NormFrame
theorem _root_.solution : Out.SecTwistSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (g : ℕ) (e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)) (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)) (r : ℕ) (M : ModelsOf F r) (k : Fin F.n) (T : ThetaData e F M k) (un : (M.X k).dom → FrPt Xo c (CAt σ)), GoodEmb c σ → ModelBase M → NegXi M → IsNormUn T un → ∀ x, FrameOK e F M k x (un x) := by
  intro _ E _ _ _ H Dw l Xo c σ g e F r M k T un hG hM hX hN x
  obtain ⟨κ, hκ, hx, hu, hs⟩ := hN x
  set b := T.co.symm x.1 with hb
  have hbx : T.co b = x.1 := T.co.apply_symm_apply _
  have hbd : b ∈ T.co ⁻¹' (M.X k).dom := by
    rw [Set.mem_preimage, hbx]; exact x.2
  have hper := T.isPer _ hbd
  refine ⟨T.Pf (T.co b), fun a j => by rw [hbx]; exact T.per _ a j, hper, hx, hu, fun hunit => ?_⟩
  obtain ⟨Hm, hH1, hH2, hH3⟩ := hper.2.2.2.2
  obtain ⟨hdet, hsym, hpos, hn⟩ := T.norm b hbd
  obtain ⟨hHm, hHdet⟩ := GlobalTheory.RiemannForm.herm_eq_of_normalised E H _ g _ T.bas _ (T.h b) (T.ta b) Hm T.sympl hper hn
    ⟨hsym, hpos⟩ hH3
  have hud := GlobalTheory.UnitDet.det_eq_prod E H Dw l Xo c σ g e F r M hG hM hX k T.Pf T.per x.1 x.2 hunit Hm
    (by rw [← hbx]; exact hH3)
  rw [hud] at hHdet
  have hnorm := norm_sq_scalar (g := g) hpos.det_pos hdet.ne_zero hκ hHdet
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    simp at hnorm
  obtain ⟨q, hq⟩ : ∃ q : (Fin g → ℂ) → ℂ, ∀ z, q z = Real.pi / 2 * ((T.h b *ᵥ z) ⬝ᵥ
      ((((T.ta b).map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ (T.h b *ᵥ z))) := ⟨_, fun _ => rfl⟩
  have hlin : Differentiable ℂ (fun z : Fin g → ℂ => T.h b *ᵥ z) :=
    (Matrix.mulVecLin (T.h b)).toContinuousLinearMap.differentiable
  have hqd : Differentiable ℂ q := by
    rw [funext hq]
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hq0 : q 0 = 0 := by simp [hq]
  obtain ⟨hA1, hA2⟩ := GlobalTheory.ThetaAH.exp_mul_thetaChar_automorphy g (T.ta b) (T.h b) Hm T.c₁ T.c₂ q hsym hpos
    T.half₁ T.half₂ hHm hq
  have hlat : ∀ lam, lam ∈ (T.Pf (T.co b)).range ↔ ∃ m n : Fin g → ℤ,
      T.h b *ᵥ lam = (fun i => (m i : ℂ)) + T.ta b *ᵥ (fun i => (n i : ℂ)) := by
    intro lam
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨v, rfl⟩ := T.bas.surjective a
      exact ⟨_, _, period_bas T.bas _ _ _ hn v⟩
    · rintro ⟨m, n, hmn⟩
      refine ⟨T.bas (Sum.elim m n), ?_⟩
      apply Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
      rw [hmn]
      exact period_bas T.bas _ _ _ hn _
  obtain ⟨Fd, hFd, hint⟩ := GlobalTheory.ThetaMean.exists_fundamentalDomain_mean_norm_sq_thetaChar g (T.ta b) (T.h b)
    T.c₁ T.c₂ _ hsym hpos hdet T.half₁ T.half₂ hlat
  obtain ⟨hθd, w0, hw0⟩ := (GlobalTheory.ThetaHalf.thetaChar_holomorphic_ne_zero g T.c₁ T.c₂ T.half₁ T.half₂).1 _ hsym hpos
  have hχ : ∀ lam : Fin g → ℂ, ∃ χ : ℂ, lam ∈ (T.Pf (T.co b)).range → ‖χ‖ = 1 ∧ ∀ z,
      Complex.exp (q (z + lam)) * thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ (z + lam)) =
        χ * Complex.exp (Real.pi * hermForm Hm z lam + Real.pi / 2 * hermForm Hm lam lam) *
          (Complex.exp (q z) * thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ z)) := by
    intro lam
    by_cases hl : lam ∈ (T.Pf (T.co b)).range
    · obtain ⟨m, n, hmn⟩ := (hlat lam).1 hl
      obtain ⟨χ, hχ⟩ := hA2 lam m n hmn
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose χl hχl using hχ
  have hfrd : ∀ j, DifferentiableOn ℂ (fun z => T.fr j (b, z) * Complex.exp (-q z))
      {z | ⊤ ≤ (F.ex k (T.Pf (T.co b)) z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j} := by
    intro j
    refine DifferentiableOn.mul ?_ (by fun_prop)
    exact (T.fr_hol j).comp (f := fun z => (b, z)) (by fun_prop) fun z hz => ⟨hbd, hz⟩
  have hval : ∀ j z (pt : Sp ℂ ⟶ Gx (un x).x),
      pt ≫ gxFst (un x).x = (F.ex k (T.Pf (T.co b)) z).left → pt ≫ gxSnd (un x).x = 𝟙 (Sp ℂ) →
      ⊤ ≤ (F.ex k (T.Pf (T.co b)) z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j →
      valAt' pt ((PPx (un x).x).U (fun _ => j)) ((un x).s.f (fun _ => j)) =
        (κ * (Complex.exp (q z) * thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ z))) *
          (T.fr j (b, z) * Complex.exp (-q z)) := by
    intro j z pt h1 h2 h3
    rw [hs j z pt h1 h2 h3, Complex.exp_neg]
    have := Complex.exp_ne_zero (q z)
    field_simp
  refine ⟨Hm, χl, fun j z => T.fr j (b, z) * Complex.exp (-q z),
    fun z => κ * (Complex.exp (q z) * thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ z)), Fd, hH1, hH2, hH3, hfrd,
    fun j z hz => mul_ne_zero (T.fr_ne j b z hbd hz) (Complex.exp_ne_zero _),
    fun j j' z hz => ?_, fun j hz => ?_, fun a j z => ⟨(hχl _ ⟨a, rfl⟩).1, ?_⟩, hval, hFd, ?_⟩
  · beta_reduce
    rw [T.fr_coc j j' b z hbd hz, mul_assoc]
  · beta_reduce
    rw [hq0, neg_zero, Complex.exp_zero, mul_one, T.fr_rig j b hbd hz, hx]
  · have hex : ∀ z, F.ex k (T.Pf (T.co b)) (z + T.Pf (T.co b) a) = F.ex k (T.Pf (T.co b)) z :=
      ex_add_period F k _ hper a
    have hO : IsOpen {z | ⊤ ≤ (F.ex k (T.Pf (T.co b)) z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j} := by
      have h1 := ((F.hol k 0 Set.univ (fun _ => T.Pf (T.co b)) isOpen_univ
        ⟨fun _ _ => hper, fun _ => differentiableOn_const _⟩).2 (Xo.univ.t.PP.L.U j) 0).1
      have h2 := h1.preimage (f := fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z)) (by fun_prop)
      convert h2 using 1
      ext z
      simp
    obtain ⟨s, hsec⟩ := T.fr_sec b hbd
    refine cancel_entire (θ := fun z => Complex.exp (q z) * thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ z))
      (f := fun z => T.fr j (b, z) * Complex.exp (-q z))
      (f' := fun z => χl (T.Pf (T.co b) a) * Complex.exp (Real.pi * hermForm Hm z (T.Pf (T.co b) a) +
        Real.pi / 2 * hermForm Hm (T.Pf (T.co b) a) (T.Pf (T.co b) a)) *
        (T.fr j (b, z + T.Pf (T.co b) a) * Complex.exp (-q (z + T.Pf (T.co b) a))))
      ((hqd.cexp).mul (hθd.comp hlin)) ?_ hO (hfrd j).continuousOn ?_ ?_ z
    · obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet) w0
      exact ⟨w, mul_ne_zero (Complex.exp_ne_zero _) (by rw [hw]; exact hw0)⟩
    · refine ContinuousOn.mul (Continuous.continuousOn ?_) ?_
      · simp only [hermForm, dotProduct]
        fun_prop
      · refine (hfrd j).continuousOn.comp (f := fun z => z + T.Pf (T.co b) a) (by fun_prop) fun z hz => ?_
        rw [Set.mem_ofPred_eq, hex]
        exact hz
    · intro z hz
      have hw : (F.ex k (T.Pf (T.co b)) z).left ≫ Xo.univ.t.G.hom = 𝟙 _ ≫ F.u k (T.Pf (T.co b)) := by
        rw [Category.id_comp]
        exact Over.w (F.ex k (T.Pf (T.co b)) z)
      have h1 := hsec j z (pullback.lift _ _ hw) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hz
      have h2 := hsec j (z + T.Pf (T.co b) a) (pullback.lift _ _ hw) (by rw [hex]; exact pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _) (by rw [hex]; exact hz)
      have h3 := h1.symm.trans h2
      have h4 := (hχl _ ⟨a, rfl⟩).2 z
      have e1 : Complex.exp (q z) * Complex.exp (-q z) = 1 := by rw [← Complex.exp_add]; simp
      have e2 : Complex.exp (q (z + T.Pf (T.co b) a)) * Complex.exp (-q (z + T.Pf (T.co b) a)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ z) * T.fr j (b, z)) * e1 + h3 +
        (T.fr j (b, z + T.Pf (T.co b) a) * Complex.exp (-q (z + T.Pf (T.co b) a))) * h4 -
        (thetaChar (T.ta b) T.c₁ T.c₂ (T.h b *ᵥ (z + T.Pf (T.co b) a)) * T.fr j (b, z + T.Pf (T.co b) a)) * e2
  · rw [← hnorm, ← hint, ← mul_div_assoc, ← MeasureTheory.integral_const_mul]
    congr 2
    ext z
    rw [← hA1 z, norm_mul, norm_mul]
    ring
end GlobalTheory.NormFrame
