-- Prove2me | solution 1 for RSSD.RLM.vT_helm
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:22.158301+00:00
-- url     : https://prove2.me/submissions/77e316e8-cf47-4951-a705-6681a91248d9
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

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace RLM










lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]


end RLM


end


section

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



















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













lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

















lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [RSSD.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [RSSD.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring





lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h




lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring


















lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h







open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY


lemma ode_Q (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (-(c4 k) * Qp k t) t := by
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h := ((ode_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((ode_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul β)
  have e : (fun t : ℝ => (t : ℂ) * Qp1 k t) =
      fun t => ((t * R1t (k ^ 2 / 4) t : ℝ) : ℂ) + β * ((t * J1t (k ^ 2 / 4) t : ℝ) : ℂ) := by
    funext t; simp only [Qp1, β]; push_cast; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Qp, β, c4]; push_cast; ring

lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

lemma dQ1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Q2 k t) t := by
  have h := (ode_Q k t ht).div (hasDerivAt_ofReal_id t) (by exact_mod_cast ht.ne')
  have hev : (fun s : ℝ => (s : ℂ) * Qp1 k s / (s : ℂ)) =ᶠ[𝓝 t] Qp1 k := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Q2]; field_simp; ring

lemma step (k t : ℝ) (ht : 0 < t) (μ : ℂ) (u v : ℝ → ℂ) (u' v' : ℂ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (-μ * u s - c4 k * v s) / (s : ℂ))
      (((-μ * u' - c4 k * v') - (-μ * u t - c4 k * v t) / (t : ℂ)) / (t : ℂ)) t := by
  have h := ((hu.const_mul (-μ)).sub (hv.const_mul (c4 k))).div (hasDerivAt_ofReal_id t)
    (by exact_mod_cast ht.ne')
  refine h.congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Pi.sub_apply]
  field_simp

lemma dQ2 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q2 k) (Q3 k t) t := by
  have h := step k t ht 1 (Qp1 k) (Qp k) _ _ (dQ1 k t ht) (hasDerivAt_Qp k t ht.ne')
  have e : (fun s : ℝ => (-(1 : ℂ) * Qp1 k s - c4 k * Qp k s) / (s : ℂ)) = Q2 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ) = Q2 k t := rfl
  rw [e2]; simp only [Q3]; ring

lemma dQ3 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q3 k) (Q4 k t) t := by
  have h := step k t ht 2 (Q2 k) (Qp1 k) _ _ (dQ2 k t ht) (dQ1 k t ht)
  have e : (fun s : ℝ => (-(2 : ℂ) * Q2 k s - c4 k * Qp1 k s) / (s : ℂ)) = Q3 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ) = Q3 k t := rfl
  rw [e2]; simp only [Q4]; ring



end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering


end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace RLM






lemma Dkap_apply (k : ℝ) (y x u : R2) : Dkap k y x u =
    -2 * (u 1 : ℂ) * Qp1 k (‖x - y‖ ^ 2) +
      4 * (((y 1 - x 1 : ℝ)) : ℂ) * (inner ℝ (x - y) u : ℝ) * PDY.Q2 k (‖x - y‖ ^ 2) := by
  simp [Dkap, ContinuousLinearMap.smulRight_apply]; rw [inner_sub_left]; push_cast; ring

lemma hasFDerivAt_kap (k : ℝ) (y x : R2) (hxy : x ≠ y) : HasFDerivAt (kap k y) (Dkap k y x) x := by
  have hs : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have hsub : HasFDerivAt (fun x' : R2 => x' - y) (ContinuousLinearMap.id ℝ R2) x :=
    (hasFDerivAt_id x).sub_const y
  have hn := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x hsub
  have hb := HasFDerivAt.comp x (PDY.dQ1 k _ hs).hasFDerivAt hn
  have hp : HasFDerivAt (fun x' : R2 => (x' 1 : ℝ)) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have ha : HasFDerivAt (fun x' : R2 => 2 * (((y 1 - x' 1 : ℝ)) : ℂ))
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (-2 : ℂ)) x := by
    have h1 := ((hasFDerivAt_const (y 1) x).sub hp)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x h1).const_mul (2 : ℂ)
    refine h2.congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.smulRight_apply]; ring
  have := ha.mul hb
  refine this.congr_fderiv ?_
  ext u
  simp [Dkap, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  ring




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

lemma hasFDerivAt_K1 (h : Hyp K U) (t : ℝ) (x : R2) (hx : x ∈ U) :
    HasFDerivAt (fun x => K1 K x t) (K2 K x t) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (fun x => K x t)) x :=
    (h.cd t x hx).fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt


lemma integrable_K (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m0 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).1)

lemma integrable_K1 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K1 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m1 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.1)

lemma integrable_K2 (h : Hyp K U) (x : R2) (hx : x ∈ U) : Integrable (K2 K x) volume := by
  obtain ⟨r, hr, -, g, hg, hb⟩ := h.bd x hx
  exact hg.mono' (h.m2 x hx) (Filter.Eventually.of_forall fun t =>
    (hb x (Metric.mem_ball_self hr) t).2.2)

lemma hasFDerivAt_int (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K x t) (∫ t, K1 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K) (F' := K1 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m0 x (hsub hx))
    (integrable_K h x0 hx0) (h.m1 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.1) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K h t x (hsub hx))

lemma hasFDerivAt_int1 (h : Hyp K U) (x0 : R2) (hx0 : x0 ∈ U) :
    HasFDerivAt (fun x => ∫ t, K1 K x t) (∫ t, K2 K x0 t) x0 := by
  obtain ⟨r, hr, hsub, g, hg, hb⟩ := h.bd x0 hx0
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := K1 K) (F' := K2 K) (bound := g) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx => h.m1 x (hsub hx))
    (integrable_K1 h x0 hx0) (h.m2 x0 hx0)
    (Filter.Eventually.of_forall fun t x hx => (hb x hx t).2.2) hg
    (Filter.Eventually.of_forall fun t x hx => hasFDerivAt_K1 h t x (hsub hx))


lemma fderiv_int_eventually (h : Hyp K U) (x : R2) (hx : x ∈ U) :
    fderiv ℝ (fun x => ∫ t, K x t) =ᶠ[nhds x] fun x => ∫ t, K1 K x t := by
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  exact (hasFDerivAt_int h y hy).fderiv


theorem laplacian_int (h : Hyp K U) (x : R2) (hx : x ∈ U) :
    Laplacian.laplacian (fun x => ∫ t, K x t) x =
      ∫ t, Laplacian.laplacian (fun x => K x t) x := by
  have hff : fderiv ℝ (fderiv ℝ (fun x => ∫ t, K x t)) x = ∫ t, K2 K x t := by
    rw [(fderiv_int_eventually h x hx).fderiv_eq]
    exact (hasFDerivAt_int1 h x hx).fderiv
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hff]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.integral_apply (integrable_K2 h x hx),
      ContinuousLinearMap.integral_apply]
    · rfl
    · exact (integrable_K2 h x hx).apply_continuousLinearMap _
  · intro i _
    exact ((integrable_K2 h x hx).apply_continuousLinearMap _).apply_continuousLinearMap _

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








lemma lap_mul_const (A : R2 → ℂ) (d : ℂ) (x : R2) (hA : ContDiffAt ℝ 2 A x) :
    Laplacian.laplacian (fun x => A x * d) x = Laplacian.laplacian A x * d := by
  have e : (fun x => A x * d) = d • A := by funext y; simp [mul_comm]
  rw [e, InnerProductSpace.laplacian_smul d hA, smul_eq_mul, mul_comm]


end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2R

attribute [local instance] instBS2R

namespace RLM

lemma bound_on {E : Type*} [NormedAddCommGroup E] (F : R2 × R2 → E) (S : Set (R2 × ℝ))
    (hS : IsCompact S) (h : ℝ) (hF : ∀ q ∈ S, ContinuousAt F (q.1, pt q.2 h)) :
    ∃ B, ∀ q ∈ S, ‖F (q.1, pt q.2 h)‖ ≤ B := by
  refine hS.exists_bound_of_continuousOn ?_
  intro q hq
  have lc : Continuous fun q : R2 × ℝ => (q.1, (pt q.2 h : R2)) := by
    have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
      funext t; ext i; fin_cases i <;> simp [pt]
    refine continuous_fst.prodMk ?_
    rw [show (fun q : R2 × ℝ => (pt q.2 h : R2)) = (fun t : ℝ => (pt t h : R2)) ∘ Prod.snd from rfl, this]
    fun_prop
  exact ((hF q hq).comp (f := fun q : R2 × ℝ => (q.1, pt q.2 h)) lc.continuousAt).continuousWithinAt

lemma Qp1_cd (k : ℝ) : ContDiffOn ℝ 2 (Qp1 k) (Set.Ioi 0) := by
  have o := isOpen_Ioi (a := (0:ℝ))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ1 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e1 : Set.EqOn (deriv (Qp1 k)) (PDY.Q2 k) (Set.Ioi 0) := fun t ht => (PDY.dQ1 k t ht).deriv
  refine ContDiffOn.congr ?_ e1
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen o]
  refine ⟨fun t ht => (PDY.dQ2 k t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have e2 : Set.EqOn (deriv (PDY.Q2 k)) (PDY.Q3 k) (Set.Ioi 0) := fun t ht => (PDY.dQ2 k t ht).deriv
  refine ContDiffOn.congr ?_ e2
  rw [contDiffOn_zero]
  exact fun t ht => (PDY.dQ3 k t ht).continuousAt.continuousWithinAt


lemma kapJ_cd (k : ℝ) (p : R2 × R2) (hp : p.1 ≠ p.2) : ContDiffAt ℝ 2 (kapJ k) p := by
  have hs : 0 < ‖p.1 - p.2‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hp); positivity
  have hQ : ContDiffAt ℝ 2 (Qp1 k) (‖p.1 - p.2‖ ^ 2) :=
    (Qp1_cd k).contDiffAt (Ioi_mem_nhds hs)
  have hn : ContDiff ℝ 2 (fun q : R2 × R2 => ‖q.1 - q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)
  have h2 : ContDiffAt ℝ 2 (fun q : R2 × R2 => Qp1 k (‖q.1 - q.2‖ ^ 2)) p :=
    hQ.comp (g := Qp1 k) (f := fun q : R2 × R2 => ‖q.1 - q.2‖ ^ 2) p hn.contDiffAt
  have hl : ContDiff ℝ 2 (fun q : R2 × R2 => (2 : ℂ) * (((q.2 1 - q.1 1 : ℝ)) : ℂ)) := by
    have : ContDiff ℝ 2 (fun q : R2 × R2 => (q.2 1 - q.1 1 : ℝ)) := by
      have c1 : ContDiff ℝ 2 (fun q : R2 × R2 => q.2 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
      have c2 : ContDiff ℝ 2 (fun q : R2 × R2 => q.1 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_fst
      exact c1.sub c2
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp this)
  exact hl.contDiffAt.mul h2

lemma kap_cd (k : ℝ) (y x : R2) (hxy : x ≠ y) : ContDiffAt ℝ 2 (kap k y) x := by
  have := (kapJ_cd k (x, y) hxy).comp x (f := fun x' => (x', y)) (by fun_prop)
  exact this


lemma inner_pt (z : R2) (a b : ℝ) : inner ℝ z (pt a b) = z 0 * a + z 1 * b := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma normsq_eq (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Fin.sum_univ_two]

/-- derivative of `x ↦ Dkap k y x u` -/
lemma hasFDerivAt_Dkap_u (k : ℝ) (y x u : R2) (hxy : x ≠ y) :
    HasFDerivAt (fun x' => Dkap k y x' u)
      ((innerSL ℝ (x - y)).smulRight (-4 * (u 1 : ℂ) * PDY.Q2 k (‖x - y‖ ^ 2)) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
          (-4 * ((inner ℝ (x - y) u : ℝ) : ℂ) * PDY.Q2 k (‖x - y‖ ^ 2)) +
        (innerSL ℝ u).smulRight (4 * (((y 1 - x 1 : ℝ)) : ℂ) * PDY.Q2 k (‖x - y‖ ^ 2)) +
        (innerSL ℝ (x - y)).smulRight (8 * (((y 1 - x 1 : ℝ)) : ℂ) * ((inner ℝ (x - y) u : ℝ) : ℂ) *
          PDY.Q3 k (‖x - y‖ ^ 2))) x := by
  have hs : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have hsub : HasFDerivAt (fun x' : R2 => x' - y) (ContinuousLinearMap.id ℝ R2) x :=
    (hasFDerivAt_id x).sub_const y
  have hn := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x hsub
  have h1 := HasFDerivAt.comp x (PDY.dQ1 k _ hs).hasFDerivAt hn
  have h2 := HasFDerivAt.comp x (PDY.dQ2 k _ hs).hasFDerivAt hn
  have hp : HasFDerivAt (fun x' : R2 => (x' 1 : ℝ)) (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have ha := Complex.ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_const (y 1) x).sub hp)
  have hb0 : HasFDerivAt (fun x' : R2 => inner ℝ (x' - y) u) (innerSL ℝ u) x := by
    have := (innerSL ℝ u).hasFDerivAt.comp x hsub
    refine (this.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun x' => by simp [real_inner_comm]
  have hb := Complex.ofRealCLM.hasFDerivAt.comp x hb0
  have hD : (fun x' => Dkap k y x' u) = fun x' => -2 * (u 1 : ℂ) * Qp1 k (‖x' - y‖ ^ 2) +
      4 * (((y 1 - x' 1 : ℝ)) : ℂ) * ((inner ℝ (x' - y) u : ℝ) : ℂ) * PDY.Q2 k (‖x' - y‖ ^ 2) := by
    funext x'; exact Dkap_apply k y x' u
  rw [hD]
  have := (h1.const_mul (-2 * (u 1 : ℂ))).add (((ha.const_mul (4:ℂ)).mul hb).mul h2)
  refine this.congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]
  ring

lemma kap_helm (k : ℝ) (y x : R2) (hxy : x ≠ y) :
    Laplacian.laplacian (kap k y) x + (k : ℂ) ^ 2 * kap k y x = 0 := by
  have hcd := kap_cd k y x hxy
  have hev : fderiv ℝ (kap k y) =ᶠ[𝓝 x] Dkap k y := by
    filter_upwards [isOpen_ne.mem_nhds hxy] with x' hx'
    exact (hasFDerivAt_kap k y x' hx').fderiv
  have dd : DifferentiableAt ℝ (fderiv ℝ (kap k y)) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have second : ∀ e : R2, fderiv ℝ (fderiv ℝ (kap k y)) x e e = fderiv ℝ (fun x' => Dkap k y x' e) x e := by
    intro e
    have h1 := fderiv_clm_apply (c := fderiv ℝ (kap k y)) (u := fun _ => e) dd
      (differentiableAt_const e)
    have h2 : fderiv ℝ (fun x' => fderiv ℝ (kap k y) x' e) x = fderiv ℝ (fun x' => Dkap k y x' e) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hev] with x' hx' using by rw [hx']
    rw [← h2, h1]; simp
  rw [RLM.lap_eq, second, second, (hasFDerivAt_Dkap_u k y x _ hxy).fderiv,
    (hasFDerivAt_Dkap_u k y x _ hxy).fderiv]
  have s0 : ‖x - y‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 (sub_ne_zero.2 hxy); positivity
  have hQ3 : ((‖x - y‖ ^ 2 : ℝ) : ℂ) * PDY.Q3 k (‖x - y‖ ^ 2) =
      -2 * PDY.Q2 k (‖x - y‖ ^ 2) - ((k ^ 2 / 4 : ℝ) : ℂ) * Qp1 k (‖x - y‖ ^ 2) := by
    simp only [PDY.Q3, PDY.c4]; rw [mul_div_cancel₀ _ (by exact_mod_cast s0)]
  have hc : ((‖x - y‖ ^ 2 : ℝ) : ℂ) = ((x 0 : ℂ) - y 0) ^ 2 + ((x 1 : ℂ) - y 1) ^ 2 := by
    rw [normsq_eq]; push_cast; simp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_pt, kap]
  simp [pt]
  push_cast at hQ3 hc ⊢
  linear_combination (8 * ((y 1 : ℂ) - x 1)) * hQ3 + (-8 * ((y 1 : ℂ) - x 1) * PDY.Q3 k (‖x - y‖ ^ 2)) * hc


lemma line_cont' (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop



lemma cT_zero (A : ℝ) (φ : ℝ → ℂ) (t : ℝ) (ht : t ∉ Set.Icc (-A) A) : cT A φ t = 0 := by
  simp [cT, Set.indicator_of_notMem ht]

lemma cT_le (A : ℝ) (φ : ℝ → ℂ) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (t : ℝ) :
    ‖cT A φ t‖ ≤ 2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t := by
  by_cases ht : t ∈ Set.Icc (-A) A
  · simp [cT, Set.indicator_of_mem ht, hM t]
  · simp [cT, Set.indicator_of_notMem ht]

lemma hypT (k : ℝ) (h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) :
    GIL.Hyp (fun x t => kapJ k (x, pt t h) * cT A φ t) {x : R2 | h < x 1} := by
  set U : Set R2 := {x : R2 | h < x 1} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous)
  have hne : ∀ x ∈ U, ∀ t : ℝ, x ≠ pt t h := by
    intro x hx t e; rw [e] at hx; simp [hUdef, pt] at hx
  have hΦ : ∀ x ∈ U, ∀ t : ℝ, ContDiffAt ℝ 2 (kapJ k) (x, pt t h) := fun x hx t => kapJ_cd k _ (hne x hx t)
  have hc : AEStronglyMeasurable (cT A φ) volume :=
    (hφ.indicator measurableSet_Icc).const_mul 2
  set K : R2 → ℝ → ℂ := fun x t => kapJ k (x, pt t h) * cT A φ t with hK
  have hsl : ∀ x ∈ U, ∀ t : ℝ, ContDiffAt ℝ 2 (fun x => kapJ k (x, pt t h)) x := fun x hx t =>
    (hΦ x hx t).comp x (f := fun x => (x, pt t h)) (by fun_prop)
  have hK1 : ∀ x ∈ U, ∀ t, GIL.K1 K x t = cT A φ t • LPG.P1 (kapJ k) (x, pt t h) := by
    intro x hx t
    exact fderiv_mul_const ((hsl x hx t).differentiableAt (by norm_num)) (cT A φ t)
  have hP1d : ∀ x ∈ U, ∀ t : ℝ, DifferentiableAt ℝ (fun x' => LPG.P1 (kapJ k) (x', pt t h)) x := by
    intro x hx t
    exact (((LPG.contDiffAt_P1 (kapJ k) _ (hΦ x hx t)).comp x (f := fun x' => (x', pt t h))
      (by fun_prop)).differentiableAt (by norm_num))
  have hK2 : ∀ x ∈ U, ∀ t, GIL.K2 K x t = cT A φ t • LPG.P2 (kapJ k) (x, pt t h) := by
    intro x hx t
    have hev : (fun x' => GIL.K1 K x' t) =ᶠ[nhds x] fun x' => cT A φ t • LPG.P1 (kapJ k) (x', pt t h) := by
      filter_upwards [hU.mem_nhds hx] with x' hx'
      exact hK1 x' hx' t
    unfold GIL.K2
    rw [hev.fderiv_eq]
    exact ((hP1d x hx t).hasFDerivAt.const_smul (cT A φ t)).fderiv
  have lc := line_cont' h
  have c0 : ∀ x ∈ U, Continuous fun t : ℝ => kapJ k (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => ((hΦ x hx t).continuousAt).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  have c1 : ∀ x ∈ U, Continuous fun t : ℝ => LPG.P1 (kapJ k) (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => ((LPG.contDiffAt_P1 (kapJ k) _ (hΦ x hx t)).continuousAt).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  have c2 : ∀ x ∈ U, Continuous fun t : ℝ => LPG.P2 (kapJ k) (x, pt t h) := fun x hx =>
    continuous_iff_continuousAt.2 fun t => (LPG.contDiffAt_P2 (kapJ k) _ (hΦ x hx t)).comp
      (f := fun s : ℝ => (x, pt s h)) (by fun_prop)
  refine ⟨hU, fun t x hx => (hsl x hx t).mul contDiffAt_const, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (c0 x hx).aestronglyMeasurable.mul hc
  · intro x hx
    have : (GIL.K1 K x) = fun t => cT A φ t • LPG.P1 (kapJ k) (x, pt t h) := funext (hK1 x hx)
    rw [this]
    exact hc.smul (c1 x hx).aestronglyMeasurable
  · intro x hx
    have : (GIL.K2 K x) = fun t => cT A φ t • LPG.P2 (kapJ k) (x, pt t h) := funext (hK2 x hx)
    rw [this]
    exact hc.smul (c2 x hx).aestronglyMeasurable
  · intro x0 hx0
    have hr : 0 < (x0 1 - h) / 2 := by simp [hUdef] at hx0; linarith
    set r := (x0 1 - h) / 2 with hrdef
    have hcb : Metric.closedBall x0 r ⊆ U := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have := coord1_le (x - x0); simp only [PiLp.sub_apply] at this
      have hx0' : h < x0 1 := hx0
      show h < x 1
      have := abs_le.1 (this.trans hx); linarith
    set S := Metric.closedBall x0 r ×ˢ Set.Icc (-A) A
    have hS : IsCompact S := (isCompact_closedBall x0 r).prod isCompact_Icc
    obtain ⟨B0, hB0⟩ := bound_on (kapJ k) S hS h fun q hq => (hΦ q.1 (hcb hq.1) q.2).continuousAt
    obtain ⟨B1, hB1⟩ := bound_on (LPG.P1 (kapJ k)) S hS h fun q hq =>
      (LPG.contDiffAt_P1 (kapJ k) _ (hΦ q.1 (hcb hq.1) q.2)).continuousAt
    obtain ⟨B2, hB2⟩ := bound_on (LPG.P2 (kapJ k)) S hS h fun q hq =>
      LPG.contDiffAt_P2 (kapJ k) _ (hΦ q.1 (hcb hq.1) q.2)
    set B := |B0| + |B1| + |B2|
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    set g : ℝ → ℝ := fun t => B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
    have hg : Integrable g volume := by
      have : Integrable ((Set.Icc (-A) A).indicator (fun _ => (1:ℝ))) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      exact (this.const_mul (2 * M)).const_mul B
    have key : ∀ (x : R2), x ∈ Metric.ball x0 r → ∀ t (X : ℝ), 0 ≤ X →
        (t ∈ Set.Icc (-A) A → X ≤ B) → ‖cT A φ t‖ * X ≤ g t := by
      intro x hx t X hX0 hXB
      by_cases ht : t ∈ Set.Icc (-A) A
      · have := cT_le A φ M hM t
        have e : (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t = 1 := by simp [Set.indicator_of_mem ht]
        rw [e, mul_one] at this
        show _ ≤ B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
        rw [e, mul_one]
        nlinarith [hXB ht, norm_nonneg (cT A φ t)]
      · rw [cT_zero A φ t ht, norm_zero, zero_mul]
        show 0 ≤ B * (2 * M * (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t)
        have : 0 ≤ (Set.Icc (-A) A).indicator (fun _ => (1:ℝ)) t :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) t
        positivity
    have hBs : ∀ x ∈ Metric.ball x0 r, ∀ t ∈ Set.Icc (-A) A, (x, t) ∈ S := fun x hx t ht =>
      ⟨Metric.ball_subset_closedBall hx, ht⟩
    refine ⟨r, hr, (Metric.ball_subset_closedBall).trans hcb, g, hg, fun x hx t => ⟨?_, ?_, ?_⟩⟩
    · show ‖kapJ k (x, pt t h) * cT A φ t‖ ≤ g t
      rw [norm_mul, mul_comm]
      exact key x hx t _ (norm_nonneg _) fun ht => (hB0 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B0; have := abs_nonneg B1; have := abs_nonneg B2; linarith)
    · rw [hK1 x ((Metric.ball_subset_closedBall.trans hcb) hx) t]
      refine (LPG.norm_smul_clm1 _ _).trans ?_
      exact key x hx t _ (norm_nonneg _) fun ht => (hB1 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B1; have := abs_nonneg B0; have := abs_nonneg B2; linarith)
    · rw [hK2 x ((Metric.ball_subset_closedBall.trans hcb) hx) t]
      refine (LPG.norm_smul_clm2 _ _).trans ?_
      exact key x hx t _ (norm_nonneg _) fun ht => (hB2 _ (hBs x hx t ht)).trans
        (by have := le_abs_self B2; have := abs_nonneg B0; have := abs_nonneg B1; linarith)



lemma vT_helm (k h A : ℝ) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ)
    (hM : ∀ t, ‖φ t‖ ≤ M) : IsHelmholtzOn {x : R2 | h < x 1} k (vT k h A φ) := by
  intro x hx
  have hH := hypT k h A φ hφ M hM
  have hne : ∀ t : ℝ, x ≠ pt t h := by
    intro t e; rw [e] at hx; simp [pt] at hx
  show Laplacian.laplacian (fun x => ∫ t, kapJ k (x, pt t h) * cT A φ t) x + _ = 0
  rw [GIL.laplacian_int hH x hx]
  have e : ∀ t : ℝ, Laplacian.laplacian (fun x => kapJ k (x, pt t h) * cT A φ t) x =
      -((k : ℂ) ^ 2) * (kapJ k (x, pt t h) * cT A φ t) := by
    intro t
    rw [LPG.lap_mul_const (fun x => kapJ k (x, pt t h)) _ x (kap_cd k _ x (hne t))]
    have := kap_helm k (pt t h) x (hne t)
    have e2 : Laplacian.laplacian (fun x => kapJ k (x, pt t h)) x = Laplacian.laplacian (kap k (pt t h)) x := rfl
    rw [e2, show kapJ k (x, pt t h) = kap k (pt t h) x from rfl]
    linear_combination (cT A φ t) * this
  simp_rw [e]
  rw [integral_const_mul]
  show -((k : ℂ) ^ 2) * vT k h A φ x + (k : ℂ) ^ 2 * vT k h A φ x = 0
  ring



end RLM

end




































end RSSD

open RSSD in
theorem solution : type_of% @RSSD.RLM.vT_helm := @RSSD.RLM.vT_helm
