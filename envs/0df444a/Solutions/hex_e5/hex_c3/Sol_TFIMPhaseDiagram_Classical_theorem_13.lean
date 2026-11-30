-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:09:33.626364+00:00
-- url     : https://prove2.me/submissions/d73a3c97-36f2-4e2c-a043-9fdc66fee98f

import Theorems.hex_92.hex_1a.Thm_TFIMPhaseDiagram_Classical_theorem_13_ate
import Theorems.hex_a9.hex_bf.Thm_TFIMPhaseDiagram_Classical_ate_glauber_contraction

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.T13
open TFIMPhaseDiagram.Classical

lemma dot_le {N : ℕ} (u v : Sphere N) : |dot u.val v.val| ≤ 1 := by
  have e : dot u.val v.val = inner ℝ u.val v.val := by
    unfold dot
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [mul_comm]
  rw [e]
  calc |inner ℝ u.val v.val| ≤ ‖u.val‖ * ‖v.val‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [u.2, v.2, one_mul]

lemma V_bound {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Sphere N) :
    |sphereInteraction J x| ≤ (1 / 2) * ∑ i, ∑ j, |J i j| := by
  unfold sphereInteraction
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul]
  calc |J i j| * |dot (x i).val (x j).val| ≤ |J i j| * 1 :=
        mul_le_mul_of_nonneg_left (dot_le _ _) (abs_nonneg _)
    _ = |J i j| := mul_one _

lemma V_meas {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Measurable (sphereInteraction (N := N) J) := by
  have hc : ∀ k : Fin N, Measurable (fun v : EuclideanSpace ℝ (Fin N) => v k) :=
    fun k => (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.measurable
  have hx : ∀ i k, Measurable (fun x : Fin n → Sphere N => (x i).val k) :=
    fun i k => (hc k).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  unfold sphereInteraction dot
  refine Measurable.const_mul (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))) _
  exact (Finset.measurable_sum _ (fun k _ => (hx i k).mul (hx j k))).const_mul _

lemma opNorm_nonneg {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ realOpNorm J := by
  unfold realOpNorm
  apply Real.sSup_nonneg
  rintro r ⟨x, _, rfl⟩
  exact abs_nonneg _

lemma covNorm_nonneg {N : ℕ} (ν : Measure (Sphere N)) : 0 ≤ sphereCovNorm ν := by
  unfold sphereCovNorm
  apply Real.sSup_nonneg
  rintro r ⟨u, _, rfl⟩
  exact integral_nonneg (fun x => sq_nonneg _)

end TFIMPhaseDiagram.Classical.T13

open TFIMPhaseDiagram.Classical in
theorem solution (n N : ℕ) (hn : 0 < n) (hN : 0 < N)
    (μ : Fin n → Measure (Sphere N)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosSemidef)
    (ρ : ℝ) (hsemi : ∀ i (w : EuclideanSpace ℝ (Fin N)),
      sphereCovNorm (tilt (μ i) (fun x => dot w x.val)) ≤ ρ)
    (hsub : realOpNorm J * ρ < 1) :
  let V := sphereInteraction J
  let ν := tilt (Measure.pi μ) V
  let C := 1/(1-realOpNorm J*ρ)
  ATE ν C ∧
  ∀ (ξ : Measure (Fin n → Sphere N)), IsProbabilityMeasure ξ → ξ ≪ ν →
    klDiv (glauberStep μ V ξ) ν ≤ ENNReal.ofReal (1-1/(C*n)) * klDiv ξ ν := by
  intro V ν C
  have hate := theorem_13_ate n N hn hN μ hμ J hJ ρ hsemi hsub
  refine ⟨hate, ?_⟩
  intro ξ hξ hac
  have hρ : 0 ≤ ρ := (T13.covNorm_nonneg _).trans (hsemi ⟨0, hn⟩ 0)
  have ht : 0 ≤ realOpNorm J * ρ := mul_nonneg (T13.opNorm_nonneg J) hρ
  have hC : 1 ≤ C := by
    show 1 ≤ 1 / (1 - realOpNorm J * ρ)
    rw [le_div_iff₀ (by linarith)]; linarith
  exact ate_glauber_contraction hn μ hμ V (T13.V_meas J) _ (T13.V_bound J) C hC hate ξ hξ hac
