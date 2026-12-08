-- Prove2me | solution 1 for Noba2018.Periodic.smallCompensatedJumpLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:04.265913+00:00
-- url     : https://prove2.me/submissions/1a3756ca-a8f4-4801-a868-be9b8d2f9ed1

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Theorems.hex_75.hex_c3.Thm_Noba2018_Periodic_negativeCompensation

open MeasureTheory Set Filter Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Large-parameter limits of the actual small negative-jump compensation.
The linear normalization distinguishes finite from infinite first moment,
whereas the quadratic normalization always vanishes. -/
theorem solution (ν : Measure ℝ) (hν : ∀ᵐ z ∂ν, z < 0)
    (h₂ : Integrable (fun z : ℝ => z^2) ν) :
    let Q (s : ℝ) := ∫ z, (Real.exp (s*z)-1-s*z)/s^2 ∂ν
    let B (s : ℝ) := ∫ z, (Real.exp (s*z)-1-s*z)/s ∂ν
    let J := ∫⁻ z, ENNReal.ofReal |z| ∂ν
    Tendsto Q atTop (𝓝 0) ∧
    (J < ⊤ → Tendsto B atTop (𝓝 (∫ z, |z| ∂ν))) ∧
    (J = ⊤ → Tendsto B atTop atTop) := by
  dsimp only
  let K (s z : ℝ) := Real.exp (s*z)-1-s*z
  let Q (s z : ℝ) := K s z/s^2
  let B (s z : ℝ) := K s z/s
  let J := ∫⁻ z, ENNReal.ofReal |z| ∂ν
  have hb (s z : ℝ) (hs : 0 < s) (hz : z < 0) :
      0 ≤ K s z ∧ K s z ≤ s*|z| ∧ K s z ≤ s^2*z^2/2 := by
    have H := negativeCompensation.1 (-(s*z)) (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le hz.le))
    rw [neg_neg] at H
    rw [abs_of_neg hz]
    dsimp [K]
    exact ⟨by linarith [H.1],by linarith [H.2.1],by nlinarith [H.2.2]⟩
  have hbQ s z (hs : 0 < s) (hz : z < 0) :
      0 ≤ Q s z ∧ Q s z ≤ z^2/2 ∧ Q s z ≤ |z|/s := by
    obtain ⟨h0,h1,h2⟩ := hb s z hs hz
    refine ⟨div_nonneg h0 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hs)).2 ?_,?_⟩
    · nlinarith
    · have h := (div_le_div_of_nonneg_right h1 (sq_nonneg s))
      have he : s*|z|/s^2 = |z|/s := by field_simp [hs.ne']
      exact h.trans_eq he
  have hbB s z (hs : 0 < s) (hz : z < 0) :
      0 ≤ B s z ∧ B s z ≤ |z| ∧ B s z ≤ (s/2)*z^2 := by
    obtain ⟨h0,h1,h2⟩ := hb s z hs hz
    refine ⟨div_nonneg h0 hs.le,(div_le_iff₀ hs).2 (by linarith [mul_comm s |z|]),(div_le_iff₀ hs).2 ?_⟩
    nlinarith
  have hQm (s : ℝ) : Measurable (Q s) := by unfold Q K; fun_prop
  have hBm (s : ℝ) : Measurable (B s) := by unfold B K; fun_prop
  have hsF : ∀ᶠ s in atTop, 0 < (s : ℝ) := eventually_gt_atTop 0
  have hQI : Tendsto (fun s => ∫ z, Q s z ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) (μ := ν) (F := Q) (f := fun _ => 0)
      (fun z : ℝ => z^2/2) (Eventually.of_forall fun s => (hQm s).aestronglyMeasurable) ?_ (h₂.div_const 2) ?_
    · simpa only [integral_zero] using h
    · filter_upwards [hsF] with s hs
      filter_upwards [hν] with z hz
      have hb := hbQ s z hs hz
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2.1
    · filter_upwards [hν] with z hz
      have hZ := (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).const_mul |z|
      exact squeeze_zero' (hsF.mono fun s hs => (hbQ s z hs hz).1)
        (hsF.mono fun s hs => (hbQ s z hs hz).2.2)
        (by
          change Tendsto (fun s : ℝ => |z|/s) atTop (𝓝 0)
          simpa only [mul_zero,div_eq_mul_inv] using hZ)
  have hBl (z : ℝ) (hz : z < 0) : Tendsto (fun s => B s z) atTop (𝓝 |z|) := by
    have hE := Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hz
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
    have h' := (hE.sub_const 1).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
    have h'' : Tendsto (fun s : ℝ => (Real.exp (s*z)-1)*s⁻¹-z) atTop (𝓝 |z|) := by
      simpa only [Function.comp_apply,id_eq,zero_sub,mul_zero,abs_of_neg hz] using h'.sub_const z
    apply h''.congr'
    filter_upwards [hsF] with s hs
    dsimp [B,K]
    field_simp [hs.ne'] <;> ring
  have hBI (s : ℝ) (hs : 0 < s) : Integrable (B s) ν := by
    refine (h₂.const_mul (s/2)).mono' (hBm s).aestronglyMeasurable ?_
    filter_upwards [hν] with z hz
    have H := hbB s z hs hz
    rw [Real.norm_of_nonneg H.1]
    exact H.2.2
  refine ⟨hQI,?_,?_⟩
  · intro hJ
    have hI : Integrable (fun z : ℝ => |z|) ν :=
      ⟨continuous_abs.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun z => abs_nonneg z)).2 hJ⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => |z|)
      (Eventually.of_forall fun s => (hBm s).aestronglyMeasurable) ?_ hI (hν.mono hBl)
    filter_upwards [hsF] with s hs
    filter_upwards [hν] with z hz
    have h := hbB s z hs hz
    rw [Real.norm_of_nonneg h.1]
    exact h.2.1
  · intro hJ
    have hM (z : ℝ) (hz : z < 0) : MonotoneOn (fun s : ℝ => B s z) (Ioi 0) := by
      have he : (fun s : ℝ => B s z) = fun s => (Real.exp (-s*(-z))-1+s*(-z))/s := by
        funext s
        dsimp [B,K]
        rw [show -s*(-z) = s*z by ring]
        ring
      rw [he]
      exact negativeCompensation.2 (-z) (neg_nonneg.mpr hz.le)
    let SN (n : ℕ) := (n : ℝ)+1
    have hSN : Tendsto SN atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hpos (n : ℕ) : 0 < SN n := by unfold SN; positivity
    have hmono : Monotone SN := fun i j hij =>
      add_le_add_left (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij) _
    have hN : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (B (SN n) z) ∂ν) atTop (𝓝 J) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (ENNReal.measurable_ofReal.comp (hBm (SN n))).aemeasurable) ?_ ?_
      · filter_upwards [hν] with z hz
        exact fun i j hij => ENNReal.ofReal_le_ofReal (hM z hz (hpos i) (hpos j) (hmono hij))
      · filter_upwards [hν] with z hz
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hBl z hz).comp hSN)
    rw [show J = ⊤ from hJ] at hN
    apply tendsto_atTop.2
    intro p
    have he := hN.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := p)))
    obtain ⟨n,hn⟩ := he.exists
    have hn0 : 0 ≤ᵐ[ν] B (SN n) := hν.mono fun z hz => (hbB _ z (hpos n) hz).1
    have hn' : p ≤ ∫ z, B (SN n) z ∂ν := by
      change ENNReal.ofReal p < (∫⁻ z, ENNReal.ofReal (B (SN n) z) ∂ν) at hn
      rw [← ofReal_integral_eq_lintegral_ofReal (hBI _ (hpos n)) hn0] at hn
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn0)).1 hn.le
    filter_upwards [eventually_ge_atTop (SN n)] with s hs
    exact hn'.trans (integral_mono_ae (hBI _ (hpos n)) (hBI s ((hpos n).trans_le hs))
      (hν.mono fun z hz => hM z hz (hpos n) ((hpos n).trans_le hs) hs))

#print axioms solution
