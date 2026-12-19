-- Prove2me | solution 1 for DynThreshRD.asymptotic_normality_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:21:17.391366+00:00
-- url     : https://prove2.me/submissions/29188c14-cff1-4fb9-914d-8ca6448d4f97
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_95.hex_be.Thm_DynThreshRD_identified_ratio_of_jumps
import Theorems.hex_13.hex_58.Thm_DynThreshRD_limit_covariance_posSemidef
import Theorems.hex_f9.hex_28.Thm_DynThreshRD_ratio_delta_method
import Theorems.hex_5f.hex_14.Thm_DynThreshRD_joint_asymptotic_normality_v2
open MeasureTheory ProbabilityTheory Filter DynThreshRD
open scoped Topology
noncomputable section
theorem solution (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    ConvInDistNormal (sampleLaw M c)
      (fun n D => Real.sqrt ((n : ℝ) * h n) *
        (tauHatRD γ c K (h n) (Tn n) D - ratio9 M T γ c f - biasRD M T γ c f K (h n)))
      (VRD M T γ c f K) := by
  let s (n : ℕ) := Real.sqrt ((n : ℝ) * h n)
  let x := tauR M T γ c f .Y
  let y := tauR M T γ c f .A
  let b (R : Resp) := 1 / 2 * xi1 K * dmu2 M T γ c f R
  let fit (R : Resp) (n : ℕ) (D : Sample n) := tauHat γ c K (h n) (Tn n) R D
  let u (R : Resp) (n : ℕ) (D : Sample n) := s n *
    (fit R n D - tauR M T γ c f R - 1 / 2 * h n ^ 2 * xi1 K * dmu2 M T γ c f R)
  let P := sampleLaw M c
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
    VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A]
  have joint : ConvInDistNormal2 P (u .Y) (u .A) S :=
    joint_asymptotic_normality_v2 M T γ c f K h Tn hcond
  have hm (R : Resp) (n : ℕ) : AEMeasurable (u R n) (P n) := by
    have H := joint.forall_aemeasurable n
    cases R
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable.comp_aemeasurable H
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.comp_aemeasurable H
  let z (R : Resp) (n : ℕ) := (hm R n).mk (u R n)
  let X (R : Resp) (n : ℕ) (D : Sample n) :=
    tauR M T γ c f R + b R * h n ^ 2 + z R n D / s n
  have meas (R : Resp) (n : ℕ) : Measurable (X R n) :=
    measurable_const.add ((hm R n).measurable_mk.div_const _)
  have joint' : ConvInDistNormal2 P (z .Y) (z .A) S := by
    apply joint.congr _ (Filter.EventuallyEq.rfl)
    intro n
    filter_upwards [(hm .Y n).ae_eq_mk, (hm .A n).ae_eq_mk] with D hY hA
    exact congrArg₂ pair hY hA
  have hpop := hcond.1.1
  obtain ⟨hd, h3, h4, ⟨η, Bf, Bm, he, _⟩, _, hpos, hO, _⟩ := hpop
  obtain ⟨hy, heq⟩ := identified_ratio_of_jumps M T γ c f K hd h3 h4 ⟨η, Bf, Bm, he⟩
  change ratio9 M T γ c f = x / y at heq
  have hzero : LittleOP P (fun _ _ => 0) (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2)) := by
    intro ε hε
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < ε * ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2) :=
      mul_pos hε (Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast hn) (hpos n)) _)
    simp [not_le.mpr hp]
  have H := ratio_delta_method P h hpos hO hcond.1.2 (X .Y) (X .A) (z .Y) (z .A)
    (fun _ _ => 0) (fun _ _ => 0) x y (b .Y) (b .A) S (meas .Y) (meas .A)
    (fun n D => by simp [X, x, s]) (fun n D => by simp [X, y, s])
    (limit_covariance_posSemidef M T γ c f K h Tn hcond) joint' hzero hzero hy.ne'
  have hv : 1 / y ^ 2 * (S 0 0 + x ^ 2 / y ^ 2 * S 1 1 - 2 * x / y * S 0 1) = VRD M T γ c f K := by
    unfold VRD
    rw [heq]
    change _ = (_ + (x / y) ^ 2 * _ - 2 * (x / y) * _) / y ^ 2
    simp [S, div_pow]
    ring
  rw [hv] at H
  apply H.congr _ (Filter.EventuallyEq.rfl)
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  have hs : s n ≠ 0 := (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (hpos n))).ne'
  filter_upwards [(hm .Y n).ae_eq_mk, (hm .A n).ae_eq_mk] with D hY hA
  have hX (R : Resp) (hz : u R n D = z R n D) : X R n D = fit R n D := by
    simp only [X, ← hz, u, mul_div_cancel_left₀ _ hs, b]
    ring
  rw [hX .Y hY, hX .A hA, heq]
  unfold biasRD
  rw [heq]
  change _ = s n * (fit .Y n D / fit .A n D - x / y -
    1 / 2 * h n ^ 2 * xi1 K * (dmu2 M T γ c f .Y - x / y * dmu2 M T γ c f .A) / y)
  dsimp only [b, s]
  ring
