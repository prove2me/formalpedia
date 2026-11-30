-- Prove2me | solution 1 for GlobalTheory.ThetaSquareIntegrable.theta_l2_of_analytic_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:47:09.331592+00:00
-- url     : https://prove2.me/submissions/b406383a-a642-444c-8416-86efe610cf99

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpMulThetaCharAutomorphy
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_98.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaCharHalfDifferentiableNeZeroFamilies
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Theorems.hex_ba.hex_6a.Thm_GlobalTheory_ThetaSquareIntegrable_eq_zero_of_entire_mul
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_ThetaSquareIntegrable_mulVec_period
import Theorems.hex_77.hex_9d.Thm_GlobalTheory_ThetaSquareIntegrable_im_form
import Theorems.hex_0d.hex_4d.Thm_GlobalTheory_ThetaSquareIntegrable_posDef_form
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_ThetaAH_exp_mul_thetaChar_automorphy
import Theorems.hex_69.hex_19.Thm_GlobalTheory_ThetaAH_hermForm_pullback
import Theorems.hex_8c.hex_29.Thm_GlobalTheory_ThetaHalf_thetaChar_holomorphic_ne_zero
import Theorems.hex_33.hex_9a.Thm_GlobalTheory_ThetaMean_exists_fundamentalDomain_mean_norm_sq_thetaChar
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open GlobalTheory GlobalTheory.ThetaSquareIntegrable
namespace GlobalTheory.ThetaSquareIntegrable
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (th : a.D₀.P.L.Sec) (Θ : ThetaDat Ha th) (w : ℂ) (y : FrPt Xo c (CAt σ)), Ha.T < w.im → y.x = Fu.u Ha.i (Ha.Pw w) → AnGen Fu Ha.i (Ha.Pw w) y (fun z => thetaChar (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z)) Θ.κ → IsThetaL2NormSquared Fu Ha.i (Ha.Pw w) y (‖Θ.κ‖ ^ 2 * (Real.sqrt (2 ^ g * ((Θ.τ w).map Complex.im).det))⁻¹) := by
  intro E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha th Θ w y hw hy hG
  obtain ⟨fr, ⟨f1, f2, f3, f4, s, f5⟩, hgen⟩ := hG
  obtain ⟨hs, hp⟩ := Θ.pos w hw
  have hper := Ha.period w hw
  have hm := mulVec_period (Ha.Pw w) Θ.bas Θ.h (Θ.τ w) (Θ.per w)
  have hh : IsUnit Θ.h.det := by
    have : Θ.h * (Matrix.of fun i k => Ha.Pw w (Θ.bas (Pi.single (.inl k) 1)) i) = 1 := by
      ext i k
      have := congrFun (Θ.per w k).1 i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using this
    exact Matrix.isUnit_det_of_right_inverse this
  have hΛ : ∀ lam, lam ∈ (Ha.Pw w).range ↔ ∃ m n : Fin g → ℤ,
      Θ.h *ᵥ lam = (fun i => (m i : ℂ)) + Θ.τ w *ᵥ (fun i => (n i : ℂ)) := by
    intro lam
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := Θ.bas.surjective v
      exact ⟨_, _, hm u⟩
    · rintro ⟨m, n, e⟩
      refine ⟨Θ.bas (Sum.elim m n), ?_⟩
      have := hm (Sum.elim m n)
      simp only [Sum.elim_inl, Sum.elim_inr] at this
      rw [← e, ← sub_eq_zero, ← Matrix.mulVec_sub] at this
      exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hh.ne_zero this)
  obtain ⟨Fd, hFd, hint⟩ := GlobalTheory.ThetaMean.exists_fundamentalDomain_mean_norm_sq_thetaChar g (Θ.τ w) Θ.h Θ.c₁ Θ.c₂
    _ hs hp hh Θ.half₁ Θ.half₂ hΛ
  obtain ⟨Hm, hHm⟩ : ∃ Hm, Hm = Θ.hᵀ * (((Θ.τ w).map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *
    Θ.h.map (starRingEnd ℂ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin g → ℂ) → ℂ, q = fun z => Real.pi / 2 * ((Θ.h *ᵥ z) ⬝ᵥ
    ((((Θ.τ w).map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ (Θ.h *ᵥ z))) := ⟨_, rfl⟩
  have hq0 : q 0 = 0 := by simp [hq]
  have hqd : Differentiable ℂ q := by
    rw [hq]
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨an1, an2⟩ := GlobalTheory.ThetaAH.exp_mul_thetaChar_automorphy g (Θ.τ w) Θ.h Hm Θ.c₁ Θ.c₂ q hs hp Θ.half₁ Θ.half₂
    hHm (fun z => by rw [hq])
  obtain ⟨θd, z₀, θne⟩ := (GlobalTheory.ThetaHalf.thetaChar_holomorphic_ne_zero g Θ.c₁ Θ.c₂ Θ.half₁ Θ.half₂).1 _ hs hp
  obtain ⟨θ, hθ⟩ : ∃ θ : (Fin g → ℂ) → ℂ, θ = fun z => thetaChar (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h *ᵥ z) := ⟨_, rfl⟩
  have hθd : Differentiable ℂ θ := by
    rw [hθ]
    refine θd.comp (f := fun z => Θ.h *ᵥ z) ?_
    exact (Matrix.mulVecLin Θ.h).toContinuousLinearMap.differentiable
  have hθ0 : ∃ z, θ z ≠ 0 := ⟨Θ.h⁻¹ *ᵥ z₀, by
    rw [hθ]
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hh, Matrix.one_mulVec] using θne⟩
  have hθz : ∀ z, thetaChar (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h *ᵥ z) = θ z := fun z => by rw [hθ]
  simp only [hθz] at an2 hint f5 hgen
  have hχ : ∀ lam : Fin g → ℂ, ∃ x : ℂ, ‖x‖ = 1 ∧ (lam ∈ (Ha.Pw w).range → ∀ z,
      Complex.exp (q (z + lam)) * θ (z + lam) = x * Complex.exp (Real.pi * hermForm Hm z lam +
        Real.pi / 2 * hermForm Hm lam lam) * (Complex.exp (q z) * θ z)) := by
    intro lam
    by_cases hl : lam ∈ (Ha.Pw w).range
    · obtain ⟨m, n, e⟩ := (hΛ lam).1 hl
      obtain ⟨x, h1, h2⟩ := an2 lam m n e
      exact ⟨x, h1, fun _ => h2⟩
    · exact ⟨1, norm_one, fun h => (hl h).elim⟩
  choose χl hχ1 hχ2 using hχ
  have hopen : ∀ U, IsOpen {z | ⊤ ≤ (Fu.ex Ha.i (Ha.Pw w) z).left ⁻¹ᵁ U} := by
    intro U
    have := ((Fu.hol Ha.i 0 Set.univ (fun _ => Ha.Pw w) isOpen_univ
      ⟨fun _ _ => hper, fun _ => differentiableOn_const _⟩).2 U 0).1
    have h2 := this.preimage (f := fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z)) (by fun_prop)
    simpa using h2
  have hex : ∀ v z, Fu.ex Ha.i (Ha.Pw w) (z + Ha.Pw w v) = Fu.ex Ha.i (Ha.Pw w) z := by
    intro v z
    open scoped MonObj in rw [Fu.ex_add _ _ hper, (Fu.ex_ker _ _ hper _).2 ⟨v, rfl⟩, mul_one]
  have hpf : ∀ v j z, ⊤ ≤ (Fu.ex Ha.i (Ha.Pw w) z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j →
      θ z * fr j z = θ (z + Ha.Pw w v) * fr j (z + Ha.Pw w v) := by
    intro v j z hz
    have hc : (Fu.ex Ha.i (Ha.Pw w) z).left ≫ Xo.univ.t.G.hom = 𝟙 _ ≫ Fu.u Ha.i (Ha.Pw w) := by
      simpa using Over.w (Fu.ex Ha.i (Ha.Pw w) z)
    rw [← f5 j z (pullback.lift _ _ hc) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hz,
      ← f5 j (z + Ha.Pw w v) (pullback.lift _ _ hc) (by rw [hex]; exact pullback.lift_fst _ _ _)
        (pullback.lift_snd _ _ _) (by rw [hex]; exact hz)]
  have hpd := posDef_form hp hh
  rw [← hHm] at hpd
  refine ⟨Hm, χl, fun j z => fr j z * Complex.exp (-q z), fun z => Θ.κ * Complex.exp (q z) * θ z, Fd,
    hpd.1, hpd.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFd, ?_⟩
  · intro u v
    obtain ⟨u, rfl⟩ := Θ.bas.surjective u
    obtain ⟨v, rfl⟩ := Θ.bas.surjective v
    rw [hHm, GlobalTheory.ThetaAH.hermForm_pullback, hm, hm, im_form hs hp, Θ.sympl, omegaStd]
    push_cast
    rfl
  · exact fun j => (f1 j).mul (hqd.neg.cexp.differentiableOn)
  · exact fun j z hz => mul_ne_zero (f2 j z hz) (Complex.exp_ne_zero _)
  · intro j j' z hz
    beta_reduce
    rw [f3 j j' z hz, mul_assoc]
  · intro j hj
    beta_reduce
    rw [hq0, neg_zero, Complex.exp_zero, mul_one, hy]
    exact f4 j hj
  · intro v j z
    refine ⟨hχ1 _, fun hz => ?_⟩
    beta_reduce
    rw [← sub_eq_zero]
    have hn := (hopen _).mem_nhds hz
    refine eq_zero_of_entire_mul (D := fun z => fr j z * Complex.exp (-q z) - χl (Ha.Pw w v) *
      Complex.exp (Real.pi * hermForm Hm z (Ha.Pw w v) + Real.pi / 2 * hermForm Hm (Ha.Pw w v) (Ha.Pw w v)) *
      (fr j (z + Ha.Pw w v) * Complex.exp (-q (z + Ha.Pw w v)))) hθd hθ0 ?_ ?_
    · have c1 : ContinuousAt (fr j) z := (f1 j).continuousOn.continuousAt hn
      have c2 : ContinuousAt (fun z => fr j (z + Ha.Pw w v)) z := by
        refine ContinuousAt.comp (f := fun z => z + Ha.Pw w v) ?_ (by fun_prop)
        refine (f1 j).continuousOn.continuousAt ((hopen _).mem_nhds ?_)
        change ⊤ ≤ (Fu.ex Ha.i (Ha.Pw w) (z + Ha.Pw w v)).left ⁻¹ᵁ _
        rw [hex]; exact hz
      have c3 := hqd.continuous
      have c4 : Continuous fun z => hermForm Hm z (Ha.Pw w v) := by
        simp only [hermForm, dotProduct]; fun_prop
      refine (c1.mul (by fun_prop)).sub ((continuousAt_const.mul ?_).mul (c2.mul (by fun_prop)))
      exact ((continuous_const.mul c4).add continuous_const).cexp.continuousAt
    · filter_upwards [hn] with x hx
      have e1 := hpf v j x hx
      have e2 := hχ2 _ ⟨v, rfl⟩ x
      have n1 := Complex.exp_ne_zero (q x)
      have n2 := Complex.exp_ne_zero (q (x + Ha.Pw w v))
      rw [Complex.exp_neg, Complex.exp_neg]
      have k1 := mul_inv_cancel₀ n1
      have k2 := mul_inv_cancel₀ n2
      generalize (Complex.exp (q x))⁻¹ = a₁ at *
      generalize (Complex.exp (q (x + Ha.Pw w v)))⁻¹ = a₂ at *
      generalize χl (Ha.Pw w v) * Complex.exp _ = A at *
      linear_combination a₁ * e1 + a₁ * a₂ * fr j (x + Ha.Pw w v) * e2 -
        a₁ * θ (x + Ha.Pw w v) * fr j (x + Ha.Pw w v) * k2 + a₂ * A * θ x * fr j (x + Ha.Pw w v) * k1
  · intro j z pt h1 h2 h3
    beta_reduce
    rw [hgen j z pt h1 h2 h3, Complex.exp_neg]
    have n1 := Complex.exp_ne_zero (q z)
    field_simp
  · rw [← hint, ← mul_div_assoc, ← MeasureTheory.integral_const_mul]
    congr 2
    funext z
    rw [← an1 z, norm_mul, norm_mul]
    ring
end GlobalTheory.ThetaSquareIntegrable
