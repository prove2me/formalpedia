-- Prove2me | solution 1 for RSSD.RLN.V_ptb2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:07.783642+00:00
-- url     : https://prove2.me/submissions/a488d08f-6dc8-45fb-b63c-795e3d4e9be9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD



section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace RLM











lemma coord1_le (z : R2) : |z 1| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0)]



end RLM

end


section

open MeasureTheory
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2

namespace GIL

variable (K : R2 → ℝ → ℂ)


variable {K}


variable {U : Set R2}

lemma hasFDerivAt_K (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K x t) (K1 K x t) x :=
  ((h.cd t x hx).differentiableAt (by norm_num)).hasFDerivAt



lemma integrable_K (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m0 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).1)

lemma integrable_K1 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K1 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m1 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.1)


lemma hasFDerivAt_int (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K x t) (∫ t, K1 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K) (F' := K1 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m0 x (hsub hx))
    (integrable_K h x0 hx0) (h.m1 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.1) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K h t x (hsub hx))






end GIL

end

section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

attribute [local instance] instNACG_CLM2'

namespace LPG

attribute [local instance] instBS2

lemma norm_smul_clm1 (c : ℂ) (A : R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

lemma norm_smul_clm2 (c : ℂ) (A : R2 →L[ℝ] R2 →L[ℝ] ℂ) : ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.smul_apply]
  refine (norm_smul_clm1 c (A v)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]


lemma contDiffAt_P1 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContDiffAt ℝ 1 (P1 Φ) q := by
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 2) (m := 1) ?_ contDiffAt_fst (by norm_num)
  · exact this
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => Φ (x', q.2)) =
        Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact h.comp _ (by fun_prop)

lemma contDiffAt_P2 (Φ : R2 × P → ℂ) (q : R2 × P) (h : ContDiffAt ℝ 2 Φ q) :
    ContinuousAt (P2 Φ) q := by
  have h1 : ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 Φ q' := h.eventually (by simp)
  have := ContDiffAt.fderiv (𝕜 := ℝ) (f := fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2))
    (g := Prod.fst) (x₀ := q) (n := 1) (m := 0) ?_ contDiffAt_fst (by norm_num)
  · exact this.continuousAt
  · have e : Function.uncurry (fun (q : R2 × P) (x' : R2) => P1 Φ (x', q.2)) =
        P1 Φ ∘ fun p : (R2 × P) × R2 => (p.2, p.1.2) := rfl
    rw [e]
    exact (contDiffAt_P1 Φ q h).comp _ (by fun_prop)



lemma integrable_wt (s : ℝ) : Integrable (wt s) volume := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  have h2 := h.comp_sub_right s
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [wt, Real.norm_eq_abs, abs_sub_comm t s]







end LPG

end


section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM














lemma coord0_le (z : R2) : |z 0| ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 1)]







end RLM

end





section

open MeasureTheory
open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering
namespace RLU



















lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity




lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring




lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring









lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring


lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]
























































lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx


































end RLU

end







section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_nonneg (u : ℝ) : 0 ≤ kp u := by unfold kp; positivity
lemma rh_nonneg (u : ℝ) : 0 ≤ rh u := by unfold rh; positivity
lemma kp_neg (u : ℝ) : kp (-u) = kp u := by simp [kp]
lemma Ke_neg (u : ℝ) : Ke (-u) = Ke u := by simp [Ke, kp_neg]

lemma kp_cont : Continuous kp :=
  (continuous_const.add continuous_abs).rpow_const fun x =>
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)))
lemma Ke_meas : Measurable Ke := ENNReal.measurable_ofReal.comp kp_cont.measurable




/-- `∫_d^∞ (1+u)^{-3/2} du = 2 (1+d)^{-1/2}` -/
lemma tail_real (d : ℝ) (hd : 0 ≤ d) :
    IntegrableOn kp (Ioi d) ∧ ∫ u in Ioi d, kp u = 2 * rh d := by
  set g : ℝ → ℝ := fun u => -2 * (1 + u) ^ (-(1/2:ℝ))
  have hder : ∀ x ∈ Ici d, HasDerivAt g (kp x) x := fun x hx => by
    have hx0 : 0 ≤ x := le_trans hd hx
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := -(1/2:ℝ)) (Or.inl (by linarith))).const_mul (-2)
    have e : kp x = -2 * (1 * -(1/2:ℝ) * (1 + x) ^ (-(1/2:ℝ) - 1)) := by
      simp only [kp, abs_of_nonneg hx0]
      rw [show -(1/2:ℝ) - 1 = -(3/2) by norm_num]; ring
    rw [e]; exact h2
  have hpos : ∀ x ∈ Ioi d, 0 ≤ kp x := fun x _ => kp_nonneg x
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [g] using this.const_mul (-2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim]
  simp only [g, rh, abs_of_nonneg hd]; ring

lemma tail_l (d : ℝ) (hd : 0 ≤ d) : ∫⁻ u in Ici d, Ke u = ENNReal.ofReal (2 * rh d) := by
  obtain ⟨hi, he⟩ := tail_real d hd
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← he]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => kp_nonneg u)).symm

/-- two-sided tail -/
lemma tail2 (d : ℝ) (hd : 0 ≤ d) :
    ∫⁻ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤ ENNReal.ofReal (4 * rh d) := by
  have hpt : ∀ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤
      (Ici d).indicator Ke u + (Ici d).indicator Ke (-u) := fun u => by
    by_cases hu : d ≤ |u|
    · rw [indicator_of_mem (show u ∈ {u : ℝ | d ≤ |u|} from hu)]
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h] at hu
        rw [indicator_of_mem (show u ∈ Ici d from hu)]; exact le_self_add
      · rw [abs_of_nonpos h] at hu
        rw [indicator_of_mem (show -u ∈ Ici d from hu), Ke_neg]; exact le_add_self
    · rw [indicator_of_notMem (show u ∉ {u : ℝ | d ≤ |u|} from hu)]; exact bot_le
  have mi : Measurable ((Ici d).indicator Ke) := Ke_meas.indicator measurableSet_Ici
  calc _ ≤ ∫⁻ u, ((Ici d).indicator Ke u + (Ici d).indicator Ke (-u)) := lintegral_mono hpt
    _ = (∫⁻ u, (Ici d).indicator Ke u) + ∫⁻ u, (Ici d).indicator Ke (-u) := lintegral_add_left mi _
    _ = ENNReal.ofReal (2 * rh d) + ENNReal.ofReal (2 * rh d) := by
        rw [lintegral_neg_eq_self (fun u => (Ici d).indicator Ke u), lintegral_indicator measurableSet_Ici,
          tail_l d hd]
    _ = ENNReal.ofReal (4 * rh d) := by
        rw [← ENNReal.ofReal_add (by have := rh_nonneg d; positivity) (by have := rh_nonneg d; positivity)]
        ring_nf



lemma Ke_tot : ∫⁻ u, Ke u ≤ ENNReal.ofReal 4 := by
  have := tail2 0 le_rfl
  have hs : {u : ℝ | (0:ℝ) ≤ |u|} = univ := eq_univ_of_forall fun u => abs_nonneg u
  rw [hs, indicator_univ] at this
  simpa [rh] using this











end RLG

end







section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_int (s : ℝ) : Integrable (fun t => kp (s - t)) := by
  refine ⟨(kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => kp_nonneg _)]
  have : ∫⁻ t, ENNReal.ofReal (kp (s - t)) = ∫⁻ t, Ke (s - t) := rfl
  rw [this, lintegral_sub_left_eq_self (fun u => Ke u) s]
  exact lt_of_le_of_lt Ke_tot ENNReal.ofReal_lt_top



end RLG

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RLN


lemma pt1 (a b : ℝ) : (pt a b : R2) 1 = b := by simp [pt]
lemma pt0 (a b : ℝ) : (pt a b : R2) 0 = a := by simp [pt]

lemma pt_ne (a b : ℝ) (hb : b ≠ 0) : (pt a b : R2) ≠ 0 := fun h => hb (by
  have := congrArg (fun z : R2 => z 1) h; simpa [pt] using this)

lemma cont_pt2 : Continuous (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) := by
  have : (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

lemma P0_cd (k : ℝ) (hk : 0 < k) : ContDiffOn ℝ 2 (P0 k) {z | z ≠ 0} :=
  RLU.phi_contDiffOn2 k hk.le 0

lemma isOpen_ne0 : IsOpen {z : R2 | z ≠ 0} := isOpen_ne

lemma P0_c0 (k : ℝ) (hk : 0 < k) : ContinuousOn (P0 k) {z | z ≠ 0} := (P0_cd k hk).continuousOn
lemma P0_c1 (k : ℝ) (hk : 0 < k) : ContinuousOn (fderiv ℝ (P0 k)) {z | z ≠ 0} :=
  (P0_cd k hk).continuousOn_fderiv_of_isOpen isOpen_ne0 (by norm_num)
lemma P0_c2 (k : ℝ) (hk : 0 < k) : ContinuousOn (fderiv ℝ (fderiv ℝ (P0 k))) {z | z ≠ 0} :=
  ((P0_cd k hk).fderiv_of_isOpen isOpen_ne0 (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    isOpen_ne0 (by norm_num)


lemma kp_lower (R u : ℝ) (hR : 0 ≤ R) (hu : |u| ≤ R) : 1 ≤ (1 + R) ^ (3/2:ℝ) * RLG.kp u := by
  unfold RLG.kp
  have h1 : (1 + R) ^ (-(3/2:ℝ)) ≤ (1 + |u|) ^ (-(3/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  calc (1:ℝ) = (1 + R) ^ (3/2:ℝ) * (1 + R) ^ (-(3/2:ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
    _ ≤ _ := by gcongr


end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n


lemma rf_eq (c0 : ℝ) (y : R2) : rf c0 y = pt (y 0) (2 * c0 - y 1) := by
  ext i; fin_cases i <;> simp [rf, pt]

lemma rf_cd (c0 : ℝ) : ContDiff ℝ 2 (rf c0) := by
  unfold rf
  have h0 : ContDiff ℝ 2 (fun y : R2 => y 0) := (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 2 (fun y : R2 => y 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  exact (h0.smul contDiff_const).add ((contDiff_const.sub h1).smul contDiff_const)

lemma sub_pt (x : R2) (a b : ℝ) : x - pt a b = pt (x 0 - a) (x 1 - b) := by
  ext i; fin_cases i <;> simp [pt]


lemma PJ_cd (k : ℝ) (hk : 0 < k) (c0 : ℝ) (q : R2 × R2) (h1 : q.1 - q.2 ≠ 0)
    (h2 : q.1 - rf c0 q.2 ≠ 0) : ContDiffAt ℝ 2 (PJ k c0) q := by
  have a1 : ContDiffAt ℝ 2 (P0 k) (q.1 - q.2) := (P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds h1)
  have a2 : ContDiffAt ℝ 2 (P0 k) (q.1 - rf c0 q.2) := (P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds h2)
  have l1 : ContDiffAt ℝ 2 (fun q : R2 × R2 => q.1 - q.2) q := by fun_prop
  have l2 : ContDiffAt ℝ 2 (fun q : R2 × R2 => q.1 - rf c0 q.2) q :=
    contDiffAt_fst.sub ((rf_cd c0).contDiffAt.comp q contDiffAt_snd)
  exact (a1.comp q l1).sub (a2.comp q l2)

lemma P0_dat (k : ℝ) (hk : 0 < k) (z : R2) (hz : z ≠ 0) : DifferentiableAt ℝ (P0 k) z :=
  ((P0_cd k hk).contDiffAt (isOpen_ne0.mem_nhds hz)).differentiableAt (by norm_num)

lemma DP0_dat (k : ℝ) (hk : 0 < k) (z : R2) (hz : z ≠ 0) : DifferentiableAt ℝ (fderiv ℝ (P0 k)) z :=
  (((P0_cd k hk).fderiv_of_isOpen isOpen_ne0 (m := 1) (by norm_num)).contDiffAt
    (isOpen_ne0.mem_nhds hz)).differentiableAt (by norm_num)

lemma P1_eq (k : ℝ) (hk : 0 < k) (c0 : ℝ) (x y : R2) (h1 : x - y ≠ 0) (h2 : x - rf c0 y ≠ 0) :
    LPG.P1 (PJ k c0) (x, y) = fderiv ℝ (P0 k) (x - y) - fderiv ℝ (P0 k) (x - rf c0 y) := by
  show fderiv ℝ (fun x' => P0 k (x' - y) - P0 k (x' - rf c0 y)) x = _
  have d1 : DifferentiableAt ℝ (fun x' => P0 k (x' - y)) x :=
    (P0_dat k hk _ h1).comp x (differentiableAt_id.sub_const y)
  have d2 : DifferentiableAt ℝ (fun x' => P0 k (x' - rf c0 y)) x :=
    (P0_dat k hk _ h2).comp x (differentiableAt_id.sub_const _)
  rw [fderiv_fun_sub d1 d2, fderiv_comp_sub (f := P0 k), fderiv_comp_sub (f := P0 k)]

lemma P2_eq (k : ℝ) (hk : 0 < k) (c0 : ℝ) (x y : R2) (h1 : x - y ≠ 0) (h2 : x - rf c0 y ≠ 0) :
    LPG.P2 (PJ k c0) (x, y) =
      fderiv ℝ (fderiv ℝ (P0 k)) (x - y) - fderiv ℝ (fderiv ℝ (P0 k)) (x - rf c0 y) := by
  show fderiv ℝ (fun x' => LPG.P1 (PJ k c0) (x', y)) x = _
  have o1 : IsOpen {x' : R2 | x' - y ≠ 0} := isOpen_ne.preimage (continuous_id.sub continuous_const)
  have o2 : IsOpen {x' : R2 | x' - rf c0 y ≠ 0} := isOpen_ne.preimage (continuous_id.sub continuous_const)
  have hev : (fun x' => LPG.P1 (PJ k c0) (x', y)) =ᶠ[𝓝 x]
      fun x' => fderiv ℝ (P0 k) (x' - y) - fderiv ℝ (P0 k) (x' - rf c0 y) := by
    filter_upwards [o1.mem_nhds h1, o2.mem_nhds h2] with x' a b
    exact P1_eq k hk c0 x' y a b
  rw [hev.fderiv_eq]
  have d1 : DifferentiableAt ℝ (fun x' => fderiv ℝ (P0 k) (x' - y)) x :=
    (DP0_dat k hk _ h1).comp x (differentiableAt_id.sub_const y)
  have d2 : DifferentiableAt ℝ (fun x' => fderiv ℝ (P0 k) (x' - rf c0 y)) x :=
    (DP0_dat k hk _ h2).comp x (differentiableAt_id.sub_const _)
  rw [fderiv_fun_sub d1 d2, fderiv_comp_sub (f := fderiv ℝ (P0 k)),
    fderiv_comp_sub (f := fderiv ℝ (P0 k))]

lemma kp_shift (u u' r : ℝ) (hr : 0 ≤ r) (h : |u - u'| ≤ r) :
    RLG.kp u ≤ (1 + r) ^ (3/2:ℝ) * RLG.kp u' := by
  unfold RLG.kp
  have h1 : 1 + |u'| ≤ (1 + |u|) * (1 + r) := by
    have : |u'| ≤ |u| + r := by
      have := abs_sub_abs_le_abs_sub u' u; rw [abs_sub_comm] at this; linarith
    nlinarith [abs_nonneg u]
  have hp : 0 < 1 + |u| := by positivity
  calc (1 + |u|) ^ (-(3/2:ℝ)) = (1 + r) ^ (3/2:ℝ) * ((1 + |u|) * (1 + r)) ^ (-(3/2:ℝ)) := by
        rw [Real.mul_rpow hp.le (by positivity), ← mul_assoc, mul_comm ((1 + r) ^ _), mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num))
        (by positivity)

/-- `LPG.hyp_of` with a merely measurable bounded density -/
theorem hyp_of' (Φ : R2 × R2 → ℂ) (γ : ℝ → R2) (hγ : Continuous γ) (c : ℝ → ℂ)
    (hc : AEStronglyMeasurable c volume)
    (M : ℝ) (hM : ∀ t, ‖c t‖ ≤ M) (U : Set R2) (hU : IsOpen U)
    (hΦ : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 Φ (x, γ t))
    (hdec : ∀ x0 ∈ U, ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t,
      ‖Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t ∧ ‖LPG.P1 Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t ∧
        ‖LPG.P2 Φ (x, γ t)‖ ≤ C * LPG.wt (x0 0) t) :
    GIL.Hyp (fun x t => Φ (x, γ t) * c t) U := by
  set K : R2 → ℝ → ℂ := fun x t => Φ (x, γ t) * c t with hK
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsl : ∀ x ∈ U, ∀ t, ContDiffAt ℝ 2 (fun x => Φ (x, γ t)) x := fun x hx t =>
    (hΦ x hx t).comp x (f := fun x => (x, γ t)) (by fun_prop)
  have hK1 : ∀ x ∈ U, ∀ t, GIL.K1 K x t = c t • LPG.P1 Φ (x, γ t) := by
    intro x hx t
    exact fderiv_mul_const ((hsl x hx t).differentiableAt (by norm_num)) (c t)
  have hP1d : ∀ x ∈ U, ∀ t, DifferentiableAt ℝ (fun x' => LPG.P1 Φ (x', γ t)) x := by
    intro x hx t
    exact (((LPG.contDiffAt_P1 Φ _ (hΦ x hx t)).comp x (f := fun x' => (x', γ t)) (by fun_prop)).differentiableAt
      (by norm_num))
  have hK2 : ∀ x ∈ U, ∀ t, GIL.K2 K x t = c t • LPG.P2 Φ (x, γ t) := by
    intro x hx t
    have hev : (fun x' => GIL.K1 K x' t) =ᶠ[nhds x] fun x' => c t • LPG.P1 Φ (x', γ t) := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hK1 x' hx' t
    unfold GIL.K2
    rw [hev.fderiv_eq]
    exact ((hP1d x hx t).hasFDerivAt.const_smul (c t)).fderiv
  refine ⟨hU, fun t x hx => (hsl x hx t).mul contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) hc
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((hΦ x hx t).continuousAt).comp (f := fun s => (x, γ s)) (by fun_prop)
  · intro x hx
    have : (GIL.K1 K x) = fun t => c t • LPG.P1 Φ (x, γ t) := funext (hK1 x hx)
    rw [this]
    refine hc.smul (Continuous.aestronglyMeasurable ?_)
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ((LPG.contDiffAt_P1 Φ _ (hΦ x hx t)).continuousAt).comp
      (f := fun s => (x, γ s)) (by fun_prop)
  · intro x hx
    have : (GIL.K2 K x) = fun t => c t • LPG.P2 Φ (x, γ t) := funext (hK2 x hx)
    rw [this]
    refine hc.smul (Continuous.aestronglyMeasurable ?_)
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (LPG.contDiffAt_P2 Φ _ (hΦ x hx t)).comp (f := fun s => (x, γ s)) (by fun_prop)
  · intro x0 hx0
    obtain ⟨r, hr, C, hb⟩ := hdec x0 hx0
    obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 hU x0 hx0
    refine ⟨min r r2, lt_min hr hr2, (Metric.ball_subset_ball (min_le_right _ _)).trans hsub,
      fun t => M * (C * LPG.wt (x0 0) t), (LPG.integrable_wt _).const_mul _ |>.const_mul _, ?_⟩
    intro x hx t
    have hxr : x ∈ Metric.ball x0 r := Metric.ball_subset_ball (min_le_left _ _) hx
    have hxU : x ∈ U := hsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    obtain ⟨b0, b1, b2⟩ := hb x hxr t
    have c0 : 0 ≤ C * LPG.wt (x0 0) t := (norm_nonneg _).trans b0
    refine ⟨?_, ?_, ?_⟩
    · show ‖Φ (x, γ t) * c t‖ ≤ M * (C * LPG.wt (x0 0) t)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul b0 (hM t) (norm_nonneg _) c0
    · show _ ≤ M * (C * LPG.wt (x0 0) t)
      rw [hK1 x hxU t]
      refine (LPG.norm_smul_clm1 _ _).trans ?_
      calc ‖c t‖ * ‖LPG.P1 Φ (x, γ t)‖ ≤ M * (C * LPG.wt (x0 0) t) :=
            mul_le_mul (hM t) b1 (norm_nonneg _) hM0
        _ = _ := by ring
    · show _ ≤ M * (C * LPG.wt (x0 0) t)
      rw [hK2 x hxU t]
      refine (LPG.norm_smul_clm2 _ _).trans ?_
      calc ‖c t‖ * ‖LPG.P2 Φ (x, γ t)‖ ≤ M * (C * LPG.wt (x0 0) t) :=
            mul_le_mul (hM t) b2 (norm_nonneg _) hM0
        _ = _ := by ring


lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) :=
  cont_pt2.comp (continuous_id.prodMk hf)

lemma rf_gpt (c0 : ℝ) (f : ℝ → ℝ) (s : ℝ) : rf c0 (gpt f s) = pt s (2 * c0 - f s) := by
  rw [rf_eq]; simp [gpt, pt]




lemma abs_c_le (x x0 : R2) (r : ℝ) (hx : x ∈ Metric.ball x0 r) :
    |x 0 - x0 0| ≤ r ∧ |x 1 - x0 1| ≤ r := by
  have hd : ‖x - x0‖ < r := by rw [← dist_eq_norm]; exact hx
  have h0 := RLM.coord0_le (x - x0)
  have h1 := RLM.coord1_le (x - x0)
  simp only [PiLp.sub_apply] at h0 h1
  exact ⟨by linarith, by linarith⟩



end RLN

end






section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

/-- bound on the compact parameter set away from the source point -/
lemma near_bd2 {E : Type*} [NormedAddCommGroup E] (F : R2 → E) (hF : ContinuousOn F {z | z ≠ 0})
    (R a b lo hi c0 ρ : ℝ) (hla : lo ≤ a) (hc : c0 < lo) (hρ : 0 < ρ) :
    ∃ B, 0 ≤ B ∧ ∀ u v x1, |u| ≤ R → lo ≤ v → v ≤ hi → a ≤ x1 → x1 ≤ b →
      ρ ≤ ‖(pt u (x1 - v) : R2)‖ →
      ‖F (pt u (x1 - v)) - F (pt u (x1 - (2 * c0 - v)))‖ ≤ B := by
  have c1 : Continuous fun p : ℝ × ℝ × ℝ => (pt p.1 (p.2.1 - p.2.2) : R2) :=
    cont_pt2.comp (continuous_fst.prodMk (continuous_snd.fst.sub continuous_snd.snd))
  have c2 : Continuous fun p : ℝ × ℝ × ℝ => (pt p.1 (p.2.1 - (2 * c0 - p.2.2)) : R2) :=
    cont_pt2.comp (continuous_fst.prodMk (continuous_snd.fst.sub (continuous_const.sub continuous_snd.snd)))
  set S : Set (ℝ × ℝ × ℝ) := (Icc (-R) R ×ˢ (Icc a b ×ˢ Icc lo hi)) ∩
    {p | ρ ≤ ‖(pt p.1 (p.2.1 - p.2.2) : R2)‖}
  have hS : IsCompact S := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const c1.norm)
  set g : ℝ × ℝ × ℝ → E := fun p => F (pt p.1 (p.2.1 - p.2.2)) - F (pt p.1 (p.2.1 - (2 * c0 - p.2.2)))
  have hg : ContinuousOn g S := by
    refine ContinuousOn.sub (hF.comp c1.continuousOn fun p hp => ?_) (hF.comp c2.continuousOn fun p hp => ?_)
    · intro h0; have := hp.2; simp only [mem_setOf_eq] at this
      rw [h0, norm_zero] at this; linarith
    · simp only [S, mem_inter_iff, mem_prod, mem_Icc] at hp
      exact pt_ne _ _ (by linarith)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hg
  refine ⟨max B 0, le_max_right _ _, fun u v x1 hu hv1 hv2 hx1 hx2 hρu => ?_⟩
  have := hB (u, x1, v) ⟨⟨⟨(abs_le.1 hu).1, (abs_le.1 hu).2⟩, ⟨hx1, hx2⟩, ⟨hv1, hv2⟩⟩, hρu⟩
  exact this.trans (le_max_left _ _)

/-- kernel decay valid down to the interface, away from the source point -/
lemma kdec2 (k : ℝ) (hk : 0 < k) (lo hi c0 a b ρ : ℝ) (hc : c0 < lo) (hla : lo ≤ a) (hρ : 0 < ρ) :
    ∃ CK, 0 ≤ CK ∧ ∀ u v x1 : ℝ, lo ≤ v → v ≤ hi → a ≤ x1 → x1 ≤ b →
      ρ ≤ ‖(pt u (x1 - v) : R2)‖ →
      ‖P0 k (pt u (x1 - v)) - P0 k (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u ∧
      ‖fderiv ℝ (P0 k) (pt u (x1 - v)) - fderiv ℝ (P0 k) (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u ∧
      ‖fderiv ℝ (fderiv ℝ (P0 k)) (pt u (x1 - v)) -
        fderiv ℝ (fderiv ℝ (P0 k)) (pt u (x1 - (2 * c0 - v)))‖ ≤ CK * RLG.kp u := by
  set M := |a| + |b| + |lo| + |hi| + 2 * |c0|
  obtain ⟨R, C, hdec⟩ := Phi_vertical_difference_decay k hk M
  set R' := max R 0
  obtain ⟨B0, hB0, h0⟩ := near_bd2 (P0 k) (P0_c0 k hk) R' a b lo hi c0 ρ hla hc hρ
  obtain ⟨B1, hB1, h1⟩ := near_bd2 (E := R2 →L[ℝ] ℂ) _ (P0_c1 k hk) R' a b lo hi c0 ρ hla hc hρ
  obtain ⟨B2, hB2, h2⟩ := near_bd2 (E := R2 →L[ℝ] R2 →L[ℝ] ℂ) _ (P0_c2 k hk) R' a b lo hi c0 ρ hla hc hρ
  set B := (B0 + B1 + B2) * (1 + R') ^ (3/2:ℝ)
  have hR' : 0 ≤ R' := le_max_right _ _
  refine ⟨max C B + 0, by positivity, fun u v x1 hv1 hv2 hx1 hx2 hρu => ?_⟩
  have hk0 : 0 ≤ RLG.kp u := RLG.kp_nonneg u
  by_cases hu : R ≤ |u|
  · have hx : |x1| ≤ |a| + |b| := by
      rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
    have hv : |v| ≤ |lo| + |hi| := by
      rw [abs_le]; constructor <;> cases abs_cases lo <;> cases abs_cases hi <;> linarith
    have hw1 : |(pt u (x1 - v) : R2) 1| ≤ M := by
      rw [pt1]; simp only [M]
      calc |x1 - v| ≤ |x1| + |v| := abs_sub _ _
        _ ≤ _ := by linarith [abs_nonneg c0]
    have hw2 : |(pt u (x1 - (2 * c0 - v)) : R2) 1| ≤ M := by
      rw [pt1]; simp only [M]
      calc |x1 - (2 * c0 - v)| ≤ |x1| + 2 * |c0| + |v| := by
            rw [abs_le]; constructor <;> cases abs_cases x1 <;> cases abs_cases c0 <;> cases abs_cases v <;> linarith
        _ ≤ _ := by linarith
    obtain ⟨d0, d1, d2, -⟩ := hdec (pt u (x1 - v)) (pt u (x1 - (2 * c0 - v))) (by simp [pt0])
      (by rw [pt0]; exact hu) hw1 hw2 0 (by simp)
    rw [pt0] at d0 d1 d2
    have hC : C ≤ max C B + 0 := by simp
    have hm : C * (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ (max C B + 0) * RLG.kp u :=
      mul_le_mul hC (by unfold RLG.kp; exact le_rfl) (by positivity) (by positivity)
    exact ⟨d0.trans hm, d1.trans hm, d2.trans hm⟩
  · push Not at hu
    have hu' : |u| ≤ R' := le_trans hu.le (le_max_left _ _)
    have hl := kp_lower R' u hR' hu'
    have key : ∀ X : ℝ, 0 ≤ X → X ≤ B0 + B1 + B2 → X ≤ (max C B + 0) * RLG.kp u := fun X hX0 hX => by
      calc X ≤ (B0 + B1 + B2) * 1 := by linarith
        _ ≤ (B0 + B1 + B2) * ((1 + R') ^ (3/2:ℝ) * RLG.kp u) := by gcongr
        _ = B * RLG.kp u := by simp only [B]; ring
        _ ≤ _ := by gcongr; simp
    refine ⟨key _ (by positivity) ?_, key _ (by positivity) ?_, key _ (by positivity) ?_⟩
    · linarith [h0 u v x1 hu' hv1 hv2 hx1 hx2 hρu]
    · linarith [h1 u v x1 hu' hv1 hv2 hx1 hx2 hρu]
    · linarith [h2 u v x1 hu' hv1 hv2 hx1 hx2 hρu]

/-- Lipschitz bound from a derivative bound -/
lemma lipf (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B) (s t : ℝ) :
    |f s - f t| ≤ B * |s - t| := by
  have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => by rw [Real.norm_eq_abs]; exact hB x) (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using this

lemma norm_pt_ge (a b : ℝ) : |a| ≤ ‖(pt a b : R2)‖ ∧ |b| ≤ ‖(pt a b : R2)‖ := by
  rw [EuclideanSpace.norm_eq]; simp only [pt, Fin.sum_univ_two]
  simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])

/-- a point at height `d` above the graph is at distance `≥ d/(1+B)` from it -/
lemma dist_graph (f : ℝ → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hl : ∀ s t, |f s - f t| ≤ B * |s - t|)
    (y : R2) (d : ℝ) (hd : 0 < d) (hy : d ≤ y 1 - f (y 0)) (s : ℝ) :
    d / (1 + B) ≤ ‖(pt (y 0 - s) (y 1 - f s) : R2)‖ := by
  obtain ⟨n1, n2⟩ := norm_pt_ge (y 0 - s) (y 1 - f s)
  have h1B : 0 < 1 + B := by linarith
  by_cases hc : d / (1 + B) ≤ |y 0 - s|
  · exact hc.trans n1
  · push Not at hc
    have := hl s (y 0); rw [abs_sub_comm s] at this
    have hf : f s ≤ f (y 0) + B * |y 0 - s| := by linarith [(abs_le.1 this).2]
    have hBm : B * |y 0 - s| ≤ B * (d / (1 + B)) := mul_le_mul_of_nonneg_left hc.le hB0
    have e : d - B * (d / (1 + B)) = d / (1 + B) := by field_simp; ring
    refine le_trans ?_ (le_trans (le_abs_self _) n2)
    linarith

lemma Dplus_open (f : ℝ → ℝ) (hfc : Continuous f) : IsOpen (Dplus f) :=
  isOpen_lt (hfc.comp (by fun_prop : Continuous fun y : R2 => y 0)) (by fun_prop)

lemma nD1 (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ) (hB : ∀ t, |deriv f t| ≤ B)
    (x : R2) (hx : x ∈ Dplus f) (t : ℝ) : x - gpt f t ≠ 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hx' : f (x 0) < x 1 := hx
  have := dist_graph f B hB0 (lipf f hd B hB) x (x 1 - f (x 0)) (by linarith) le_rfl t
  intro h0; rw [gpt, sub_pt] at h0; rw [h0, norm_zero] at this
  have : 0 < (x 1 - f (x 0)) / (1 + B) := div_pos (by linarith) (by linarith)
  linarith

lemma nD2 (f : ℝ → ℝ) (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo)
    (x : R2) (hx : x ∈ Dplus f) (t : ℝ) : x - rf c0 (gpt f t) ≠ 0 := by
  have : f (x 0) < x 1 := hx
  rw [rf_gpt, sub_pt]; exact pt_ne _ _ (by linarith [hlo t, hlo (x 0)])

/-- the reflected boundary potential is regular on all of `D⁺` -/
theorem V_hyp2 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc) :
    GIL.Hyp (fun x t => PJ k c0 (x, gpt f t) * c t) (Dplus f) := by
  have hfc : Continuous f := hd.continuous
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hl := lipf f hd B hB
  have n1 := nD1 f hd B hB
  have n2 := nD2 f lo c0 hlo hc0
  refine hyp_of' (PJ k c0) (gpt f) (gpt_cont f hfc) c hc Mc hMc _ (Dplus_open f hfc)
    (fun x hx t => PJ_cd k hk c0 _ (n1 x hx t) (n2 x hx t)) ?_
  intro x0 hx0
  have hx0' : f (x0 0) < x0 1 := hx0
  set d := x0 1 - f (x0 0)
  have hdp : 0 < d := by simp only [d]; linarith
  have h1B : 0 < 1 + B := by linarith
  set r := d / (4 * (1 + B))
  have hr : 0 < r := by positivity
  have hrB : r * (1 + B) = d / 4 := by simp only [r]; field_simp
  set ρ := (d / 2) / (1 + B)
  have hρ : 0 < ρ := by positivity
  obtain ⟨CK, hCK, hK⟩ := kdec2 k hk lo hi c0 lo (x0 1 + r) ρ hc0 le_rfl hρ
  refine ⟨r, hr, CK * (1 + r) ^ (3/2:ℝ), fun x hx t => ?_⟩
  obtain ⟨d0, d1⟩ := abs_c_le x x0 r hx
  have hxd : d / 2 ≤ x 1 - f (x 0) := by
    have := hl (x 0) (x0 0)
    have a1 := (abs_le.1 this).2
    have a2 : B * |x 0 - x0 0| ≤ B * r := mul_le_mul_of_nonneg_left d0 hB0
    have a3 := (abs_le.1 d1).1
    simp only [d] at hrB ⊢; nlinarith
  have hρx := dist_graph f B hB0 hl x (d / 2) (by linarith) hxd t
  obtain ⟨k0, k1, k2⟩ := hK (x 0 - t) (f t) (x 1) (hlo t) (hhi t)
    (by linarith [hlo (x 0)]) (by linarith [(abs_le.1 d1).2]) hρx
  have e1 : x - gpt f t = pt (x 0 - t) (x 1 - f t) := by rw [gpt, sub_pt]
  have e2 : x - rf c0 (gpt f t) = pt (x 0 - t) (x 1 - (2 * c0 - f t)) := by rw [rf_gpt, sub_pt]
  have hs : CK * RLG.kp (x 0 - t) ≤ CK * (1 + r) ^ (3/2:ℝ) * LPG.wt (x0 0) t := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (kp_shift _ _ r hr.le ?_) hCK
    rw [show x 0 - t - (x0 0 - t) = x 0 - x0 0 by ring]; exact d0
  have hxD : x ∈ Dplus f := by show f (x 0) < x 1; linarith
  have m1 := n1 x hxD t
  have m2 := n2 x hxD t
  refine ⟨?_, ?_, ?_⟩
  · show ‖P0 k (x - gpt f t) - P0 k (x - rf c0 (gpt f t))‖ ≤ _
    rw [e1, e2]; exact k0.trans hs
  · rw [P1_eq k hk c0 x _ m1 m2, e1, e2]; exact k1.trans hs
  · rw [P2_eq k hk c0 x _ m1 m2, e1, e2]; exact k2.trans hs



end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

theorem V_fd2 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
    (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)
    (x : R2) (hx : x ∈ Dplus f) (u : R2) :
    fderiv ℝ (V k c0 f c) x u = ∫ t, c t * (fderiv ℝ (P0 k) (x - gpt f t) u -
      fderiv ℝ (P0 k) (x - rf c0 (gpt f t)) u) := by
  have hH := V_hyp2 k hk f hd B hB lo hi c0 hlo hhi hc0 c hc Mc hMc
  have hfd := (GIL.hasFDerivAt_int hH x hx).fderiv
  have hv : V k c0 f c = fun x => ∫ t, PJ k c0 (x, gpt f t) * c t := rfl
  rw [hv, hfd, ContinuousLinearMap.integral_apply (GIL.integrable_K1 hH x hx)]
  congr 1; funext t
  have n1 := nD1 f hd B hB x hx t
  have n2 := nD2 f lo c0 hlo hc0 x hx t
  have hcd : ContDiffAt ℝ 2 (fun x => PJ k c0 (x, gpt f t)) x :=
    (PJ_cd k hk c0 _ n1 n2).comp x (f := fun x => (x, gpt f t)) (by fun_prop)
  have : GIL.K1 (fun x t => PJ k c0 (x, gpt f t) * c t) x t = c t • LPG.P1 (PJ k c0) (x, gpt f t) :=
    fderiv_mul_const (hcd.differentiableAt (by norm_num)) (c t)
  rw [this, P1_eq k hk c0 x _ n1 n2]; rfl

/-- kernel bound for `V` and `∇V` at points at height `≥ δ` above `Γ` and below `L` -/
theorem V_ptb2 (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
    (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
    (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (δ L : ℝ) (hδ : 0 < δ) :
    ∃ CK, 0 ≤ CK ∧ ∀ (c : ℝ → ℂ), AEStronglyMeasurable c volume → ∀ Mc, (∀ s, ‖c s‖ ≤ Mc) →
      ∀ x : R2, δ ≤ x 1 - f (x 0) → x 1 ≤ L →
      ‖V k c0 f c x‖ ≤ CK * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ ∧
      ∀ e : R2, ‖fderiv ℝ (V k c0 f c) x e‖ ≤ CK * ‖e‖ * ∫ s, RLG.kp (x 0 - s) * ‖c s‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1B : 0 < 1 + B := by linarith
  obtain ⟨CK, hCK, hK⟩ := kdec2 k hk lo hi c0 lo L (δ / (1 + B)) hc0 le_rfl (by positivity)
  refine ⟨CK, hCK, fun c hc Mc hMc x hxδ hxL => ?_⟩
  have hxD : x ∈ Dplus f := by show f (x 0) < x 1; linarith
  have hint : Integrable (fun s => RLG.kp (x 0 - s) * ‖c s‖) :=
    (RLG.kp_int (x 0)).mul_bdd hc.norm (c := Mc) (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hMc s)
  have e1 : ∀ s, x - gpt f s = pt (x 0 - s) (x 1 - f s) := fun s => by rw [gpt, sub_pt]
  have e2 : ∀ s, x - rf c0 (gpt f s) = pt (x 0 - s) (x 1 - (2 * c0 - f s)) := fun s => by
    rw [rf_gpt, sub_pt]
  have kb := fun s => hK (x 0 - s) (f s) (x 1) (hlo s) (hhi s) (by linarith [hlo (x 0)]) hxL
    (dist_graph f B hB0 (lipf f hd B hB) x δ hδ hxδ s)
  refine ⟨?_, fun e => ?_⟩
  · refine (norm_integral_le_of_norm_le (hint.const_mul CK) (Eventually.of_forall fun s => ?_)).trans
      (le_of_eq (integral_const_mul _ _))
    show ‖(P0 k (x - gpt f s) - P0 k (x - rf c0 (gpt f s))) * c s‖ ≤ CK * (RLG.kp (x 0 - s) * ‖c s‖)
    rw [norm_mul, e1, e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kb s).1 (norm_nonneg _)
  · rw [V_fd2 k hk f hd B hB lo hi c0 hlo hhi hc0 c hc Mc hMc x hxD e]
    refine (norm_integral_le_of_norm_le ((hint.const_mul (CK * ‖e‖))) (Eventually.of_forall fun s => ?_)).trans
      (le_of_eq (by rw [integral_const_mul]))
    rw [norm_mul, e1, e2, ← ContinuousLinearMap.sub_apply]
    calc ‖c s‖ * ‖(fderiv ℝ (P0 k) (pt (x 0 - s) (x 1 - f s)) -
          fderiv ℝ (P0 k) (pt (x 0 - s) (x 1 - (2 * c0 - f s)))) e‖
        ≤ ‖c s‖ * (CK * RLG.kp (x 0 - s) * ‖e‖) :=
          mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _)).trans
            (mul_le_mul_of_nonneg_right (kb s).2.1 (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring







end RLN

end







end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLN.V_ptb2 := @RSSD.RLN.V_ptb2
