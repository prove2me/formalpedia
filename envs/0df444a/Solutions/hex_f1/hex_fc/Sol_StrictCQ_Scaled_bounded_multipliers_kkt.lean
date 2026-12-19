-- Prove2me | solution 1 for StrictCQ.Scaled.bounded_multipliers_kkt
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T09:27:53.441551+00:00
-- url     : https://prove2.me/submissions/c09286de-c7d0-4a68-9449-7122f6fd2931

import Mathlib
import Definitions.hex_5f.hex_31.Def_StrictCQ_Scaled_Setting
import Definitions.hex_a6.hex_e0.Def_StrictCQ_Scaled_Conditions

open Filter Topology
open scoped InnerProductSpace

namespace StrictCQ.Scaled

lemma grad_cont {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have h : gradient f = fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ f x) := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

end StrictCQ.Scaled

theorem solution {n m p : ℕ} (C : StrictCQ.Scaled.Constraints n m p) (hC : C.IsC1)
    (xs : EuclideanSpace ℝ (Fin n)) (hxs : xs ∈ C.feasible)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → Fin m → ℝ) (mu : ℕ → Fin p → ℝ)
    (hx : Tendsto x atTop (𝓝 xs)) (hmu : ∀ k j, 0 ≤ mu k j)
    (h13 : ∀ j, Tendsto (fun k => min (mu k j) (-(C.g j (x k)))) atTop (𝓝 0))
    (h22 : Tendsto (fun k => (max 1 (max ‖lam k‖ ‖mu k‖))⁻¹ *
      ‖gradient f (x k) + ∑ i, lam k i • gradient (C.h i) (x k) +
        ∑ j, mu k j • gradient (C.g j) (x k)‖) atTop (𝓝 0))
    (hbdd : BddAbove (Set.range fun k => max ‖lam k‖ ‖mu k‖)) :
    C.IsKKT f xs := by
  obtain ⟨R, hR⟩ := hbdd
  have hR' : ∀ k, max ‖lam k‖ ‖mu k‖ ≤ R := fun k => hR ⟨k, rfl⟩
  let z : ℕ → (Fin m → ℝ) × (Fin p → ℝ) := fun k => (lam k, mu k)
  have hz : ∀ k, z k ∈ Metric.closedBall (0 : (Fin m → ℝ) × (Fin p → ℝ)) R := by
    intro k
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact hR' k
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hz
  have hl : Tendsto (fun k => lam (φ k)) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp hlim
  have hu : Tendsto (fun k => mu (φ k)) atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp hlim
  have hxφ : Tendsto (fun k => x (φ k)) atTop (𝓝 xs) := hx.comp hφ.tendsto_atTop
  have hgf := StrictCQ.Scaled.grad_cont hf
  have hgh := fun i => StrictCQ.Scaled.grad_cont (hC.1 i)
  have hgg := fun j => StrictCQ.Scaled.grad_cont (hC.2 j)
  have hcg := fun j => (hC.2 j).continuous
  refine ⟨a.1, a.2, ?_, ?_, ?_⟩
  · intro j
    have := (continuous_apply j).tendsto a.2 |>.comp hu
    exact ge_of_tendsto this (Eventually.of_forall fun k => hmu _ j)
  · intro j hj
    have hneg : C.g j xs < 0 := lt_of_le_of_ne (hxs.2 j) hj
    have h1 : Tendsto (fun k => min (mu (φ k) j) (-(C.g j (x (φ k))))) atTop
        (𝓝 (min (a.2 j) (-(C.g j xs)))) := by
      refine Tendsto.min ((continuous_apply j).tendsto a.2 |>.comp hu) ?_
      exact ((hcg j).tendsto xs |>.comp hxφ).neg
    have h2 := (h13 j).comp hφ.tendsto_atTop
    have h3 := tendsto_nhds_unique h1 h2
    rcases min_choice (a.2 j) (-(C.g j xs)) with h | h
    · rw [h] at h3; exact h3
    · rw [h] at h3; linarith
  · set G : ℕ → EuclideanSpace ℝ (Fin n) := fun k => gradient f (x k) + ∑ i, lam k i • gradient (C.h i) (x k) +
        ∑ j, mu k j • gradient (C.g j) (x k) with hG
    have hGlim : Tendsto (fun k => G (φ k)) atTop
        (𝓝 (gradient f xs + ∑ i, a.1 i • gradient (C.h i) xs + ∑ j, a.2 j • gradient (C.g j) xs)) := by
      refine Tendsto.add (Tendsto.add ((hgf.tendsto xs).comp hxφ) ?_) ?_
      · refine tendsto_finsetSum _ fun i _ => Tendsto.smul ?_ ((hgh i).tendsto xs |>.comp hxφ)
        exact (continuous_apply i).tendsto a.1 |>.comp hl
      · refine tendsto_finsetSum _ fun j _ => Tendsto.smul ?_ ((hgg j).tendsto xs |>.comp hxφ)
        exact (continuous_apply j).tendsto a.2 |>.comp hu
    have hN : Tendsto (fun k => ‖G (φ k)‖) atTop (𝓝 0) := by
      have h22' := (h22.comp hφ.tendsto_atTop).const_mul (max 1 R)
      rw [mul_zero] at h22'
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h22'
      have hM1 : (1 : ℝ) ≤ max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖) := le_max_left _ _
      have hM2 : max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖) ≤ max 1 R := max_le_max le_rfl (hR' _)
      have hpos : 0 < max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖) := by linarith
      simp only [Function.comp]
      have hnn : 0 ≤ ‖G (φ k)‖ := norm_nonneg _
      have e : ‖G (φ k)‖ = max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖) *
          ((max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖))⁻¹ * ‖G (φ k)‖) := by
        field_simp
      calc ‖G (φ k)‖ = max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖) *
          ((max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖))⁻¹ * ‖G (φ k)‖) := e
        _ ≤ max 1 R * ((max 1 (max ‖lam (φ k)‖ ‖mu (φ k)‖))⁻¹ * ‖G (φ k)‖) :=
          mul_le_mul_of_nonneg_right hM2 (mul_nonneg (inv_nonneg.2 hpos.le) hnn)
    exact tendsto_nhds_unique hGlim (tendsto_zero_iff_norm_tendsto_zero.2 hN)
