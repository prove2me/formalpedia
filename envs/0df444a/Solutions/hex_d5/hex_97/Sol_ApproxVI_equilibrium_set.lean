-- Prove2me | solution 1 for ApproxVI.equilibrium_set
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:46:28.583902+00:00
-- url     : https://prove2.me/submissions/78ec586e-b9ec-4f45-9fad-44ca7aaf6ab0

import Mathlib
import Definitions.hex_91.hex_f6.Def_ApproxVI_Ttilde

open Topology ApproxVI

lemma avi_eqset_wNorm_le {d : ℕ} (ν : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    |x i| / ν i ≤ wNorm ν x :=
  le_ciSup (f := fun i => |x i| / ν i) (Set.finite_range _).bddAbove i

lemma avi_eqset_wNorm_neg {d : ℕ} (ν x : Fin d → ℝ) : wNorm ν (-x) = wNorm ν x := by
  simp [wNorm]

lemma avi_eqset_wNorm_add {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (x y : Fin d → ℝ) :
    wNorm ν (x + y) ≤ wNorm ν x + wNorm ν y := by
  have h0 : ∀ z : Fin d → ℝ, 0 ≤ wNorm ν z := fun z =>
    Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hν i).le
  refine Real.iSup_le (fun i => ?_) (add_nonneg (h0 x) (h0 y))
  calc |(x + y) i| / ν i ≤ (|x i| + |y i|) / ν i :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (hν i).le
    _ = |x i| / ν i + |y i| / ν i := add_div _ _ _
    _ ≤ _ := add_le_add (avi_eqset_wNorm_le ν x i) (avi_eqset_wNorm_le ν y i)

lemma avi_eqset_wNorm_le_norm {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i)
    (x : Fin d → ℝ) : wNorm ν x ≤ (∑ j, (ν j)⁻¹) * ‖x‖ := by
  have hC : 0 ≤ ∑ j, (ν j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hν j)).le
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hC (norm_nonneg _))
  calc |x i| / ν i = (ν i)⁻¹ * ‖x i‖ := by rw [Real.norm_eq_abs, div_eq_inv_mul]
    _ ≤ (ν i)⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (inv_pos.2 (hν i)).le
    _ ≤ (∑ j, (ν j)⁻¹) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (inv_pos.2 (hν j)).le) (Finset.mem_univ i))
        (norm_nonneg _)

theorem solution {d : ℕ} (ν : Fin d → ℝ) (hν : ∀ i, 0 < ν i) (α : ℝ)
    (hα : 0 < α ∧ α < 1) (T : (Fin d → ℝ) → (Fin d → ℝ))
    (hT : ∀ x y, wNorm ν (T x - T y) ≤ α * wNorm ν (x - y))
    (Jstar : Fin d → ℝ) (hJstar : T Jstar = Jstar) (ε : ℝ) (hε : 0 < ε) :
    (∀ J, (J ∈ Ttilde ν T ε J ↔ wNorm ν (T J - J) ≤ ε) ∧
        ((0 : Fin d → ℝ) ∈ (fun y => y - J) '' Ttilde ν T ε J ↔ wNorm ν (T J - J) ≤ ε)) ∧
      Jstar ∈ {J | wNorm ν (T J - J) ≤ ε} ∧
      IsClosed {J | wNorm ν (T J - J) ≤ ε} ∧
      {J | wNorm ν (T J - J) ≤ ε} ∈ 𝓝 Jstar := by
  have hmem : ∀ J, J ∈ Ttilde ν T ε J ↔ wNorm ν (T J - J) ≤ ε := fun J => by
    show wNorm ν (J - T J) ≤ ε ↔ _
    rw [← avi_eqset_wNorm_neg, neg_sub]
  let f : (Fin d → ℝ) → ℝ := fun J => wNorm ν (T J - J)
  have hf1 : ∀ J J', f J ≤ f J' + (1 + α) * wNorm ν (J - J') := fun J J' => by
    have e : T J - J = (T J' - J') + ((T J - T J') + -(J - J')) := by abel
    calc f J = wNorm ν ((T J' - J') + ((T J - T J') + -(J - J'))) := by rw [← e]
      _ ≤ f J' + (wNorm ν (T J - T J') + wNorm ν (-(J - J'))) :=
          (avi_eqset_wNorm_add ν hν _ _).trans
            (add_le_add_right (avi_eqset_wNorm_add ν hν _ _) _)
      _ ≤ f J' + (α * wNorm ν (J - J') + wNorm ν (J - J')) := by
          rw [avi_eqset_wNorm_neg]; gcongr; exact hT J J'
      _ = f J' + (1 + α) * wNorm ν (J - J') := by ring
  have hcont : Continuous f := by
    refine (LipschitzWith.of_dist_le' (K := (1 + α) * ∑ j, (ν j)⁻¹) fun J J' => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff, mul_assoc]
    constructor
    · have := hf1 J J'
      have := avi_eqset_wNorm_le_norm ν hν (J - J')
      nlinarith [hα.1]
    · have := hf1 J' J
      have := avi_eqset_wNorm_le_norm ν hν (J' - J)
      rw [← norm_neg (J - J'), neg_sub] at *
      nlinarith [hα.1]
  have hf0 : f Jstar = 0 := by
    simp only [f, hJstar, sub_self, wNorm, Pi.zero_apply, abs_zero, zero_div,
      Real.iSup_const_zero]
  refine ⟨fun J => ⟨hmem J, ?_⟩, ?_, isClosed_le hcont continuous_const, ?_⟩
  · rw [← hmem]
    constructor
    · rintro ⟨y, hy, h⟩
      rwa [sub_eq_zero.1 h] at hy
    · exact fun h => ⟨J, h, sub_self J⟩
  · show f Jstar ≤ ε
    rw [hf0]; exact hε.le
  · refine Filter.mem_of_superset ((isOpen_lt hcont continuous_const).mem_nhds ?_)
      fun J (hJ : f J < ε) => le_of_lt hJ
    show f Jstar < ε
    rw [hf0]; exact hε
