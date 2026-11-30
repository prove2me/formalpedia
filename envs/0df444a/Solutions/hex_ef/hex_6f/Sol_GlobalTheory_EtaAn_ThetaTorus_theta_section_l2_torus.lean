-- Prove2me | solution 1 for GlobalTheory.EtaAn.ThetaTorus.theta_section_l2_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:06:30.734421+00:00
-- url     : https://prove2.me/submissions/3c07a532-6f73-4190-849c-9eef2c01a5bf

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Theorems.hex_67.hex_1e.Thm_GlobalTheory_EtaAn_ThetaTorus_setAverage_equiv
import Theorems.hex_b1.hex_22.Thm_GlobalTheory_EtaAn_ThetaTorus_Hf_add_re
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaAn GlobalTheory.EtaAn.ThetaTorus
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open MeasureTheory
namespace GlobalTheory.EtaAn.ThetaTorus
namespace _root_.GlobalTheory.EtaAn.ThetaTorus
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pm : D.La →+ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ) (T : _root_.ReciprocityTheory.ChartRestriction.G.I2.PT E) (ψ : (Fin g → ℂ) ≃ₗ[ℂ] _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)), _root_.GlobalTheory.EtaAn.IsTorusOf D ty Pm Hm T ψ → Differentiable ℂ θ → (∀ a z, θ (z + Pm a) = (((Int.negOnePow (D.EF a (H.w0 • a)) : ℤˣ) : ℤ) : ℂ) * Complex.exp (Real.pi * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z (Pm a) + Real.pi / 2 * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (Pm a) (Pm a)) * θ z) → MeasureTheory.IsAddFundamentalDomain Pm.range Fd MeasureTheory.volume → (fun v : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim => θ (ψ.symm (v 0))) ∈ T.Sec 1 1 ∧ T.l2 1 (fun v : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim => θ (ψ.symm (v 0))) = (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re)) / (MeasureTheory.volume Fd).toReal ∧ ∀ z, Real.sqrt (T.ptN2 1 (fun v : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim => θ (ψ.symm (v 0))) (fun _ => ψ z)) = ‖θ z‖ * Real.exp (-(Real.pi / 2) * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re) := by
  intro E _ _ _ H D g ty Pm Hm T ψ θ Fd hT hθ hper hFd
  unfold _root_.GlobalTheory.EtaAn.IsTorusOf at hT
  obtain ⟨-, -, hψ, hL, -, heps⟩ := hT
  have hIJ : ∀ v w : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim,
      _root_.ReciprocityTheory.ChartRestriction.G.I2.HC v w = _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (ψ.symm (v 0)) (ψ.symm (w 0)) := by
    intro v w
    unfold _root_.ReciprocityTheory.ChartRestriction.G.I2.HC
    rw [Fin.sum_univ_one, ← hψ, ψ.apply_symm_apply, ψ.apply_symm_apply]
  have hpt : ∀ z, T.ptN2 1 (fun v : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim => θ (ψ.symm (v 0))) (fun _ => ψ z)
      = ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re) := by
    intro z
    unfold _root_.ReciprocityTheory.ChartRestriction.G.I2.PT.ptN2
    rw [hIJ]
    simp only [ψ.symm_apply_apply, Nat.cast_one, _root_.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold _root_.ReciprocityTheory.ChartRestriction.G.I2.PT.Sec
    refine ⟨?_, ?_⟩
    · have hl : Differentiable ℂ (fun v : Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim => ψ.symm (v 0)) :=
        (LinearMap.toContinuousLinearMap
          (ψ.symm : _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim →ₗ[ℂ] (Fin g → ℂ))).differentiable.comp (differentiable_apply 0)
      exact hθ.comp hl
    · intro p hp v
      obtain ⟨a, ha⟩ := (hL (p 0)).1 (hp 0)
      have h1 : ψ.symm ((v + p) 0) = ψ.symm (v 0) + Pm a := by
        rw [Pi.add_apply, map_add, ← ha, ψ.symm_apply_apply]
      simp only [h1, hper, hIJ, Fin.prod_univ_one, ← ha, heps, ψ.symm_apply_apply, Nat.cast_one,
        _root_.one_mul, pow_one]
      ring_nf
  · let ψR : (Fin g → ℂ) ≃L[ℝ] _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim :=
      (ψ.restrictScalars ℝ).toContinuousLinearEquiv
    let e : (Fin g → ℂ) ≃L[ℝ] (Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim) :=
      ψR.trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ (_root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim)).symm
    have he : ∀ z, e z = fun _ => ψ z := fun z => rfl
    haveI : (volume : Measure (Fin 1 → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim)).IsAddHaarMeasure :=
      Measure.pi.isAddHaarMeasure _
    unfold _root_.ReciprocityTheory.ChartRestriction.G.I2.PT.l2
    refine (_root_.GlobalTheory.EtaAn.ThetaTorus.setAverage_equiv volume volume e _ _).trans ?_
    simp only [he, hpt]
    have hS : e ⁻¹' T.fd 1 = ψ ⁻¹' ZSpan.fundamentalDomain T.b := by
      ext z
      simp [_root_.ReciprocityTheory.ChartRestriction.G.I2.PT.fd, he]
    rw [hS]
    let emap : Submodule.span ℤ (Set.range T.b) → Pm.range := fun x =>
      ⟨ψ.symm x, by
        obtain ⟨a, ha⟩ := (hL x).1 x.2
        exact ⟨a, by rw [← ha, ψ.symm_apply_apply]⟩⟩
    have hbij : Function.Bijective emap := by
      refine ⟨fun x y h => ?_, fun y => ?_⟩
      · have h' := congrArg (fun u : Pm.range => ψ (u : Fin g → ℂ)) h
        simp only [emap, ψ.apply_symm_apply] at h'
        exact Subtype.ext h'
      · obtain ⟨y, a, rfl⟩ := y
        exact ⟨⟨ψ (Pm a), (hL _).2 ⟨a, rfl⟩⟩, Subtype.ext (by simp [emap])⟩
    haveI : Countable Pm.range := hbij.2.countable
    have hψm : Measurable (ψ : (Fin g → ℂ) → _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim) := ψR.continuous.measurable
    have hFdS : IsAddFundamentalDomain Pm.range (ψ ⁻¹' ZSpan.fundamentalDomain T.b) volume :=
      (ZSpan.isAddFundamentalDomain T.b (Measure.map ψ volume)).preimage_of_equiv
        (MeasurePreserving.quasiMeasurePreserving ⟨hψm, rfl⟩) hbij
        (fun x z => by
          show ψ ((emap x : Fin g → ℂ) + z) = (x : _root_.ReciprocityTheory.ChartRestriction.G.I2.Vsp T.dim) + ψ z
          simp [emap])
    have hinv : ∀ (h : Pm.range) (z : Fin g → ℂ),
        ‖θ (h +ᵥ z)‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (h +ᵥ z) (h +ᵥ z)).re)
          = ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re) := by
      rintro ⟨_, a, rfl⟩ z
      show ‖θ (Pm a + z)‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (Pm a + z) (Pm a + z)).re)
        = ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re)
      have hexp := _root_.GlobalTheory.EtaAn.ThetaTorus.Hf_add_re (ψ z) (ψ (Pm a))
      rw [← map_add] at hexp
      simp only [hψ] at hexp
      have hs : ‖((((Int.negOnePow (D.EF a (H.w0 • a)) : ℤˣ) : ℤ) : ℂ))‖ = 1 := by
        rcases Int.units_eq_one_or (Int.negOnePow (D.EF a (H.w0 • a))) with h | h <;> simp [h]
      have hre : (↑Real.pi * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z (Pm a) + ↑Real.pi / 2 * _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (Pm a) (Pm a)).re
          = Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z (Pm a)).re + Real.pi / 2 * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (Pm a) (Pm a)).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [add_comm, hper, norm_mul, norm_mul, hs, Complex.norm_exp, hre, hexp, _root_.one_mul,
        mul_pow, mul_comm (Real.exp _ ^ 2), _root_.mul_assoc, sq (Real.exp _), ← Real.exp_add,
        ← Real.exp_add]
      ring_nf
    rw [setAverage_eq, measureReal_def, hFdS.measure_eq hFd, hFdS.setIntegral_eq hFd (f := fun z =>
      ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re)) hinv,
      smul_eq_mul, div_eq_inv_mul]
  · intro z
    rw [hpt z]
    have hsq : Real.exp (-Real.pi * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re)
        = Real.exp (-(Real.pi / 2) * (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm z z).re) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hsq, ← mul_pow]
    exact Real.sqrt_sq (by positivity)
end _root_.GlobalTheory.EtaAn.ThetaTorus
end GlobalTheory.EtaAn.ThetaTorus
