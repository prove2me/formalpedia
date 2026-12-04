-- Prove2me | solution 1 for MultitaskContracts.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:16:54.976893+00:00
-- url     : https://prove2.me/submissions/c19c1d6d-2413-4e4e-a5b5-04df94c3f4ea

import Mathlib
import Definitions.hex_9a.hex_b5.Def_MultitaskContracts_Instance

open MultitaskContracts

/-- Per-task utility: `p_k t_k − c_k` under effort, `q_k t_k` under shirking. -/
noncomputable def lemma14_f {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K)
    (tk : K → ℝ) (S : Finset K) (k : K) : ℝ :=
  if k ∈ S then I.p k * tk k - I.c k else I.q k * tk k

/-- By the marginals (eq. (1)), the agent's utility under a separable contract is
`t₀ + ∑_k f_k(S)`. -/
theorem lemma14_utility {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (t₀ : ℝ)
    (tk : K → ℝ) (S : Finset K) :
    I.toSetting.expect S (fun Y => t₀ + ∑ k ∈ Y, tk k) - I.toSetting.cost S =
      t₀ + ∑ k, lemma14_f I tk S k := by
  have hmarg : ∀ k, ∑ Y, I.P S Y * (if k ∈ Y then tk k else 0) =
      (if k ∈ S then I.p k else I.q k) * tk k := by
    intro k
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    split_ifs with hk
    · rw [I.marginal_mem S k hk]
    · rw [I.marginal_not_mem S k hk]
  have hexp : I.toSetting.expect S (fun Y => t₀ + ∑ k ∈ Y, tk k) =
      t₀ + ∑ k, (if k ∈ S then I.p k else I.q k) * tk k := by
    have hY : ∀ Y : Finset K, ∑ k ∈ Y, tk k = ∑ k, if k ∈ Y then tk k else 0 := by
      intro Y; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp only [ContractSetting.expect, Instance.toSetting]
    simp_rw [hY, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, I.P_sum, one_mul, Finset.sum_comm]
    simp_rw [hmarg]
  rw [hexp]
  simp only [Instance.toSetting, Instance.cost, lemma14_f]
  have hc : ∑ k ∈ S, I.c k = ∑ k, if k ∈ S then I.c k else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hc, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- Changing `S` only at `k` changes `∑_j f_j` only in the `k`-th term. -/
theorem lemma14_toggle {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (tk : K → ℝ)
    (S S' : Finset K) (k : K) (h : ∀ j, j ≠ k → (j ∈ S' ↔ j ∈ S)) :
    ∑ j, lemma14_f I tk S' j = ∑ j, lemma14_f I tk S j - lemma14_f I tk S k +
      lemma14_f I tk S' k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (lemma14_f I tk S) (Finset.mem_univ k)]
  have : ∑ j ∈ Finset.univ.erase k, lemma14_f I tk S' j =
      ∑ j ∈ Finset.univ.erase k, lemma14_f I tk S j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [lemma14_f, h j (Finset.ne_of_mem_erase hj)]
  rw [this]; ring

theorem solution {K : Type*} [Fintype K] [DecidableEq K] (I : Instance K) (t₀ : ℝ) (tk : K → ℝ)
    (ht₀ : 0 ≤ t₀) (htk : ∀ k, 0 ≤ tk k) (S : Finset K) :
    I.Implements (fun Y => t₀ + ∑ k ∈ Y, tk k) S ↔
      ∀ k, (k ∈ S → I.q k * tk k ≤ I.p k * tk k - I.c k) ∧
        (k ∉ S → I.p k * tk k - I.c k ≤ I.q k * tk k) := by
  simp only [Instance.Implements, ContractSetting.Implements, lemma14_utility]
  constructor
  · intro h k
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have h1 := h (S.erase k)
      rw [lemma14_toggle I tk S (S.erase k) k (fun j hj => by simp [hj])] at h1
      have e1 : lemma14_f I tk S k = I.p k * tk k - I.c k := by simp [lemma14_f, hk]
      have e2 : lemma14_f I tk (S.erase k) k = I.q k * tk k := by simp [lemma14_f]
      linarith
    · have h1 := h (insert k S)
      rw [lemma14_toggle I tk S (insert k S) k (fun j hj => by simp [hj])] at h1
      have e1 : lemma14_f I tk S k = I.q k * tk k := by simp [lemma14_f, hk]
      have e2 : lemma14_f I tk (insert k S) k = I.p k * tk k - I.c k := by simp [lemma14_f]
      linarith
  · intro h S'
    have : ∀ k, lemma14_f I tk S' k ≤ lemma14_f I tk S k := by
      intro k
      by_cases a : k ∈ S <;> by_cases b : k ∈ S' <;>
        simp only [lemma14_f, a, b, if_true, if_false, le_refl]
      · exact (h k).1 a
      · exact (h k).2 a
    linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => this k]
