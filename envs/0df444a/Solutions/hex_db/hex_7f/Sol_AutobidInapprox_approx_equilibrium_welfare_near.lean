-- Prove2me | solution 1 for AutobidInapprox.approx_equilibrium_welfare_near
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:08:22.59322+00:00
-- url     : https://prove2.me/submissions/9b0b19a4-2acc-49a3-bcad-4c92c273fe60

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ff.hex_bf.Thm_AutobidInapprox_approx_equilibrium_near_exact

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ |I.welfare x - I.welfare x'| ≤ ε := by
  set V : ℝ := ∑ i, ∑ j, I.val i j
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hV.1 i j
  have hε' : 0 < ε / (V + 1) := by positivity
  obtain ⟨δ, hδ, hnear⟩ := approx_equilibrium_near_exact I hV hNR (ε / (V + 1)) hε'
  refine ⟨δ, hδ, fun β h0 h1 m x ha => ?_⟩
  obtain ⟨m', x', heq, _, hx⟩ := hnear β h0 h1 m x ha
  refine ⟨m', x', heq, ?_⟩
  have hdiff : I.welfare x - I.welfare x' = ∑ i, ∑ j, (x i j - x' i j) * I.val i j := by
    unfold Instance.welfare
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff]
  calc |∑ i, ∑ j, (x i j - x' i j) * I.val i j|
      ≤ ∑ i, |∑ j, (x i j - x' i j) * I.val i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(x i j - x' i j) * I.val i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ε / (V + 1) * I.val i j := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hV.1 i j)]
        exact mul_le_mul_of_nonneg_right (hx i j) (hV.1 i j)
    _ = ε / (V + 1) * V := by simp only [V, Finset.mul_sum]
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
