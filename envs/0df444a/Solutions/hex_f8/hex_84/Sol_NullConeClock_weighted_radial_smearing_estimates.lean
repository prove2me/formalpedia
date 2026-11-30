-- Prove2me | solution 1 for NullConeClock.weighted_radial_smearing_estimates
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:35:05.877245+00:00
-- url     : https://prove2.me/submissions/1ab906a5-d771-4c1a-ba29-ac467c3a51bb

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Theorems.hex_87.hex_0e.Thm_NullConeClock_two_smearing_gram_and_bracket

open Real Filter intervalIntegral
open scoped Topology

-- BEGIN SOLUTION HELPERS
private noncomputable def moment (n : ℕ) (f : ℝ → ℝ) (r : ℝ) :=
  ∫ x in (0:ℝ)..1, (1+r*(x-1/2))^n * f x

private theorem moment_diff (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f) :
    Differentiable ℝ (moment n f) := by
  induction n generalizing f with
  | zero =>
    have hz : moment 0 f = fun _ : ℝ => ∫ x in (0:ℝ)..1, f x := by
      funext r
      simp [moment]
    rw [hz]
    exact differentiable_const _
  | succ n ih =>
    let g := fun x : ℝ => (x-1/2)*f x
    have hg : Continuous g := by dsimp [g]; fun_prop
    have step : moment (n+1) f = fun r => moment n f r + r*moment n g r := by
      funext r
      have eqn (x : ℝ) : (1+r*(x-1/2))^(n+1)*f x =
          (1+r*(x-1/2))^n*f x + r*((1+r*(x-1/2))^n*g x) := by dsimp [g]; rw [pow_succ]; ring
      unfold moment
      simp_rw [eqn]
      simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [integral_add,integral_const_mul]
    rw [step]
    exact (ih f hf).add (differentiable_id.mul (ih g hg))

private theorem relative_bound {f : ℝ → ℝ} (hd : DifferentiableAt ℝ f 0) (h0 : f 0 = 1) :
    ∃ C > 0, ∀ᶠ r in 𝓝 (0:ℝ), |f r - 1| ≤ C*|r| := by
  obtain ⟨C,hC,h⟩ := hd.isBigO_sub.exists_pos
  exact ⟨C,hC,by simpa [h0,Real.norm_eq_abs] using h.bound⟩

theorem solution :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let M := fun (n : ℕ) (f : ℝ → ℝ) (r : ℝ) => ∫ x in (0:ℝ)..1, (1+r*(x-1/2))^n * f x
    let a := M 3 (fun x => u x^2)
    let b := M 3 (fun x => u x * v x)
    let d := M 3 (fun x => v x^2)
    let D := fun r => a r * d r - (b r)^2
    let K := fun r => M 2 (fun x => deriv u x * v x) r + r*M 1 (fun x => u x*v x) r +
      r^2*M 0 (fun x => u x * ∫ y in (0:ℝ)..x, v y) r
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      0 < a r ∧ 0 < D r ∧ |K r / (Real.pi/4)-1| ≤ C*|r| ∧
      |Real.sqrt (D r) / (Real.sqrt 10/32)-1| ≤ C*|r| := by
  intro u v M a b d D K
  obtain ⟨hder,hu2,hv2,huv,_,_,hpair⟩ := NullConeClock.two_smearing_gram_and_bracket
  have hder' (x : ℝ) : deriv u x = 4*π*v x := (hder x).deriv
  have cu : Continuous u := by dsimp [u]; fun_prop
  have cv : Continuous v := by dsimp [v]; fun_prop
  have cd : Continuous (deriv u) := by rw [funext hder']; fun_prop
  have cV : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..x, v y) :=
    (intervalIntegral.differentiable_integral_of_continuous cv).continuous
  have dm (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f) : Differentiable ℝ (M n f) := moment_diff n f hf
  have da : Differentiable ℝ a := dm _ _ (cu.pow 2)
  have db : Differentiable ℝ b := dm _ _ (cu.mul cv)
  have dd : Differentiable ℝ d := dm _ _ (cv.pow 2)
  have dD : Differentiable ℝ D := (da.mul dd).sub (db.pow 2)
  have dK : Differentiable ℝ K := ((dm _ _ (cd.mul cv)).add (differentiable_id.mul (dm _ _ (cu.mul cv)))).add
    ((differentiable_id.pow 2).mul (dm _ _ (cu.mul cV)))
  have a0 : a 0 = 5/32 := by simpa [a,M,u] using hu2
  have b0 : b 0 = 0 := by simpa [b,M,u,v] using huv
  have d0 : d 0 = 1/16 := by simpa [d,M,v] using hv2
  have D0 : D 0 = 10/32^2 := by dsimp only [D]; rw [a0,b0,d0]; norm_num
  have k0 : K 0 = π/4 := by simpa [K,M,u,v] using hpair
  have hD : 0 < D 0 := by rw [D0]; norm_num
  have sqrt0 : sqrt (D 0) = sqrt 10 / 32 := by rw [D0,Real.sqrt_div (by norm_num)]; norm_num
  obtain ⟨C,hC,hK⟩ := relative_bound ((dK 0).div_const (π/4)) (by simp [k0,Real.pi_ne_zero])
  obtain ⟨B,hB,hG⟩ := relative_bound (((dD 0).sqrt hD.ne').div_const (sqrt 10/32)) (by simp [sqrt0])
  have posA := da.continuous.continuousAt (x := 0) |>.eventually (lt_mem_nhds (show 0 < a 0 by rw [a0]; norm_num))
  have posD := (dD.continuous.continuousAt (x := 0)).eventually (lt_mem_nhds hD)
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp (((posA.and posD).and hK).and hG)
  refine ⟨max C B,hC.trans_le (le_max_left _ _),δ,hδ,?_⟩
  intro r hr
  obtain ⟨⟨⟨ha,hd⟩,hk⟩,hg⟩ := small (by simpa [Real.dist_eq] using hr)
  exact ⟨ha,hd,hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
