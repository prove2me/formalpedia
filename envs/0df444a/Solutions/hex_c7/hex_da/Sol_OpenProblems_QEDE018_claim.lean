-- Prove2me | solution 1 for OpenProblems.QEDE018.claim
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:10:39.799404+00:00
-- url     : https://prove2.me/submissions/38bf4d71-4ce6-4989-8eea-5162d9ae086e

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Theorems.hex_da.hex_7c.Thm_OpenProblems_QEDE018_tileProb_tendsto_one_of_one_le
import Theorems.hex_3e.hex_0d.Thm_OpenProblems_QEDE018_witProb_le_tileProb
import Theorems.hex_32.hex_fb.Thm_OpenProblems_QEDE018_witProb_tendsto_poisson
import Theorems.hex_77.hex_0e.Thm_OpenProblems_QEDE018_tileProb_le_witProb_add
import Theorems.hex_f5.hex_69.Thm_OpenProblems_QEDE018_witnessWeight_le

namespace QEDE018Reduction

open OpenProblems.QEDE018

/-- A witness of size at most `K` is a witness of size at most any `K' ≥ K`. -/
theorem hasSmallWitness_mono {c n : ℕ} (T : Fin n → Fin 4 → Fin c) {K K' : ℕ} (hK : K ≤ K')
    (h : HasSmallWitness T K) : HasSmallWitness T K' := by
  obtain ⟨a, ha1, haK, rest⟩ := h
  exact ⟨a, ha1, haK.trans hK, rest⟩

/-- The witness probability is monotone in the size bound. -/
theorem witProb_mono (c n : ℕ) {K K' : ℕ} (hK : K ≤ K') : witProb c n K ≤ witProb c n K' := by
  unfold witProb
  gcongr
  exact Nat.card_mono (Set.toFinite _) (fun T hT => hasSmallWitness_mono T hK hT)

theorem witnessWeight_nonneg (a : ℕ) : 0 ≤ witnessWeight a := by
  unfold witnessWeight
  positivity

/-- For `0 < l`, the partial means `μ_K(l)` increase with `K`. -/
theorem witnessMean_mono {l : ℝ} (hl : 0 < l) : Monotone (witnessMean l) := by
  intro K K' hK
  unfold witnessMean
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl hK
  · intro a _ _
    exact mul_nonneg (witnessWeight_nonneg a) (pow_nonneg hl.le a)

/-- For `0 < l < 1`, the partial means are bounded by `∑ a l^a = l / (1 - l)^2`. -/
theorem witnessMean_le {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (K : ℕ) :
    witnessMean l K ≤ l / (1 - l) ^ 2 := by
  have hnorm : ‖l‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hl0]; exact hl1
  have hsum : Summable (fun a : ℕ => (a : ℝ) * l ^ a) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr (fun a => by simp)
  calc witnessMean l K
      ≤ ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * l ^ a := by
        unfold witnessMean
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (witnessWeight_le a (Finset.mem_Icc.mp ha).1)
          (pow_nonneg hl0.le a)
    _ ≤ ∑' a : ℕ, (a : ℝ) * l ^ a :=
        hsum.sum_le_tsum _ (fun a _ => mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hl0.le a))
    _ = l / (1 - l) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one hnorm

/-- The subcritical half: for `0 < l < 1` the tiling probability converges to
`1 - exp (-sup_K μ_K(l)) < 1`. -/
theorem tileProb_tendsto_lt_one (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ L : ℝ, Filter.Tendsto (fun c : ℕ => tileProb c ⌊l * (c : ℝ) ^ 2⌋₊) Filter.atTop (nhds L) ∧
      L < 1 := by
  set S : ℝ := ⨆ K, witnessMean l K with hS
  have hbdd : BddAbove (Set.range (witnessMean l)) :=
    ⟨l / (1 - l) ^ 2, by rintro _ ⟨K, rfl⟩; exact witnessMean_le hl0 hl1 K⟩
  have hmono := witnessMean_mono hl0
  have hle : ∀ K, witnessMean l K ≤ S := fun K => le_ciSup hbdd K
  have htend : Filter.Tendsto (witnessMean l) Filter.atTop (nhds S) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨1 - Real.exp (-S), ?_, by linarith [Real.exp_pos (-S)]⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `K₁` with `exp (-μ_{K₁}) < exp (-S) + ε/3`
  have hexp : Filter.Tendsto (fun K => Real.exp (-witnessMean l K)) Filter.atTop
      (nhds (Real.exp (-S))) :=
    (Real.continuous_exp.tendsto _).comp htend.neg
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hexp) (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := tileProb_le_witProb_add l hl0 hl1 (ε / 3) (by positivity)
  set K := max K₁ K₂
  have hpois := witProb_tendsto_poisson l hl0 K
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpois) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hK₂
  refine ⟨max N₁ N₂, fun c hc => ?_⟩
  have hc₁ : N₁ ≤ c := le_of_max_le_left hc
  have hc₂ : N₂ ≤ c := le_of_max_le_right hc
  set n := ⌊l * (c : ℝ) ^ 2⌋₊
  have hw := hN₁ c hc₁
  rw [Real.dist_eq] at hw
  have hup := hN₂ c hc₂
  have hmonoK : witProb c n K₂ ≤ witProb c n K := witProb_mono c n (le_max_right _ _)
  have hlow : witProb c n K ≤ tileProb c n := witProb_le_tileProb c n K
  have hK1 := hK₁ K (le_max_left _ _)
  rw [Real.dist_eq] at hK1
  have hexpK : Real.exp (-S) ≤ Real.exp (-witnessMean l K) :=
    Real.exp_le_exp.mpr (neg_le_neg (hle K))
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := (abs_lt.mp hw).1
    have := (abs_lt.mp hK1).2
    linarith
  · have := (abs_lt.mp hw).2
    linarith

end QEDE018Reduction

open QEDE018Reduction OpenProblems.QEDE018 in
theorem solution : OpenProblems.QEDE018.Claim := by
  intro l hl
  by_cases h1 : 1 ≤ l
  · exact ⟨1, tileProb_tendsto_one_of_one_le l h1, fun _ => rfl,
      fun h => absurd h (not_lt.mpr h1)⟩
  · obtain ⟨L, hL, hL1⟩ := tileProb_tendsto_lt_one l hl (lt_of_not_ge h1)
    exact ⟨L, hL, fun h => absurd h (by linarith), fun _ => hL1⟩
