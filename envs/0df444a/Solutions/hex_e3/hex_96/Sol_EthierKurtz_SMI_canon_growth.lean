-- Prove2me | solution 1 for EthierKurtz.SMI.canon_growth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:33:28.930446+00:00
-- url     : https://prove2.me/submissions/5fbfe199-1697-4f6b-ae7c-dbd103218914

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_9a.hex_f0.Thm_Birkhoff1931_tendsto_birkhoffAverage_condExp

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.GrowthAux

lemma iterate_shift (k : ℕ) (x : ℤ → ℝ) :
    (fun (x : ℤ → ℝ) (j : ℤ) => x (j + 1))^[k] x = fun j => x (j + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    ext j; congr 1; push_cast; ring_nf

end EthierKurtz.SMI.GrowthAux

open EthierKurtz EthierKurtz.SMI EthierKurtz.SMI.GrowthAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (n : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℝ≥0 => canonX n t x / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨hshift, hcent, hδ, hmom, hmix⟩ := h
  set T : (ℤ → ℝ) → (ℤ → ℝ) := fun x j => x (j + 1) with hT
  have hTm : Measurable T := measurable_pi_lambda _ fun k => measurable_pi_apply _
  have hTmp : MeasurePreserving T μ μ := ⟨hTm, hshift⟩
  have hf : Integrable (fun x : ℤ → ℝ => |x 1|) μ := by
    have h1 : MemLp (fun x : ℤ → ℝ => x 1) 1 μ :=
      (hmom 1).mono_exponent (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    exact (memLp_one_iff_integrable.1 h1).abs
  have hB := Birkhoff1931.tendsto_birkhoffAverage_condExp μ T hTmp _ hf
  filter_upwards [hB] with x hx
  -- the averages are bounded
  obtain ⟨B, hBnd⟩ : ∃ B, ∀ N : ℕ, birkhoffAverage ℝ T (fun x : ℤ → ℝ => |x 1|) N x ≤ B := by
    obtain ⟨B, hB⟩ := hx.bddAbove_range
    exact ⟨B, fun N => hB ⟨N, rfl⟩⟩
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, |x ((k : ℤ) + 1)| ≤ max B 0 * N := by
    intro N
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [hN]
    have h1 := hBnd N
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul] at h1
    have h2 : ∑ k ∈ Finset.range N, |(T^[k] x) 1| = ∑ k ∈ Finset.range N, |x ((k : ℤ) + 1)| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iterate_shift]; congr 2; ring
    rw [h2] at h1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [inv_mul_le_iff₀ hNpos] at h1
    nlinarith [le_max_left B 0]
  set C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  -- bound
  have hbound : ∀ t : ℝ≥0, |canonX n t x / (1 + (t : ℝ)) ^ 2| ≤
      C * Real.sqrt ((n + 1 : ℕ) : ℝ) / (1 + (t : ℝ)) := by
    intro t
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hsq : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    unfold canonX
    set M := ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
    have hM : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * t := Nat.floor_le (by positivity)
    have hS : |∑ k ∈ Finset.range M, x ((k : ℤ) + 1)| ≤ C * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hsum M)
    rw [abs_div, abs_mul, abs_inv, abs_of_pos hsq, abs_of_pos (by positivity : (0:ℝ) < (1 + t) ^ 2)]
    rw [div_le_div_iff₀ (by positivity) hpos]
    have hsqsq : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * |∑ k ∈ Finset.range M, x ((k : ℤ) + 1)| * (1 + t)
        ≤ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (C * (((n + 1 : ℕ) : ℝ) * t)) * (1 + t) := by
          gcongr
          exact hS.trans (mul_le_mul_of_nonneg_left hM hC)
      _ = C * Real.sqrt ((n + 1 : ℕ) : ℝ) * t * (1 + t) := by
          have key : (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) =
              Real.sqrt ((n + 1 : ℕ) : ℝ) := by
            rw [inv_mul_eq_div, div_eq_iff hsq.ne']; exact hsqsq.symm
          calc (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * (C * (((n + 1 : ℕ) : ℝ) * t)) * (1 + t)
              = C * t * (1 + t) * ((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ)) := by ring
            _ = _ := by rw [key]; ring
      _ ≤ C * Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 + t) ^ 2 := by
          have : 0 ≤ C * Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
          nlinarith
  have hlim : Tendsto (fun t : ℝ≥0 => C * Real.sqrt ((n + 1 : ℕ) : ℝ) / (1 + (t : ℝ))) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
  exact squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact hbound t) hlim
