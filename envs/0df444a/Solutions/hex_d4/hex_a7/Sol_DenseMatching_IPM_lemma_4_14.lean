-- Prove2me | solution 1 for DenseMatching.IPM.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T10:46:10.085585+00:00
-- url     : https://prove2.me/submissions/cd4d2b3f-d48b-4031-9721-714323eca291

import Mathlib
import Definitions.hex_53.hex_b8.Def_DenseMatching_IPM_FlowLP

open Matrix

open DenseMatching DenseMatching.IPM
/-! Lemma 4.14 (p. 50). On `K_{n/2,n/2}` (`n = 2k ≥ 2^20`), for costs `c ∈ [10, 11]^E`, the point
`f_e = 2/n`, `μ₀ = 21/n` is eligible, `B⊤f = d`, and the deviations `ν_e = 10(μ_e/μ₀ − 1)` satisfy
`|ν_e| ≤ 10/21 < 1/2` for every edge. -/
/-- Step 1: the size `k` (hence `n = 2k` and every division below) is positive. -/
lemma k0 (k : ℕ) (hk : 2 ^ 19 ≤ k) : 0 < (k : ℝ) := by
  positivity

/-- Step 2: the target `μ₀ = 21/n = 21/(2k)` is positive. -/
lemma mu_pos (k : ℕ) (hk : 2 ^ 19 ≤ k) : 0 < 21 / (2 * k : ℝ) := by
  positivity

/-- Step 3: the flow `f_e = 2/n = 2/(2k)` is strictly positive on every edge. -/
lemma fp_pos (k : ℕ) (hk : 2 ^ 19 ≤ k) : 0 < 2 / (2 * k : ℝ) := by
  positivity

/-- Step 4: the scaling identities (only for `0 < x`):
`f_e c_e / μ₀ = 2 c_e / 21` with `f_e = 2/x`, `μ₀ = 21/x`, and `f_e c_e = 2 c_e / x`. -/
lemma fc_mu (x c : ℝ) (hx : 0 < x) : 2 / x * c / (21 / x) = 2 * c / 21 ∧ 2 / x * c = 2 * c / x := by
  field_simp; exact ⟨trivial, trivial⟩

namespace P2MHole01_ba587095
theorem solution (c n : ℝ) (hn : (0 : ℝ) < n) (hlo : (10 : ℝ) ≤ c) (hi : c ≤ (11 : ℝ)) :
  (9 / 10 : ℝ) * ((21 : ℝ) / n) ≤ (2 : ℝ) * c / n ∧ (2 : ℝ) * c / n ≤ (11 / 10 : ℝ) * ((21 : ℝ) / n) := by
  constructor
  · field_simp [hn]
    nlinarith
  · field_simp [hn]
    nlinarith
end P2MHole01_ba587095

/-- Step 5: per edge, the centrality `f_e c_e = 2 c_e / n` lies in
`[9/10 · μ₀, 11/10 · μ₀]` (equivalently `18.9 ≤ 2 c_e ≤ 23.1`) for `c_e ∈ [10, 11]`. -/
lemma cost_bound (c n : ℝ) (hn : 0 < n) (hlo : 10 ≤ c) (hi : c ≤ 11) :
    9 / 10 * (21 / n) ≤ 2 * c / n ∧ 2 * c / n ≤ 11 / 10 * (21 / n) := by
  (first | exact P2MHole01_ba587095.solution c n hn hlo hi | (apply P2MHole01_ba587095.solution <;> assumption))

namespace P2MHole02_e6d09538
theorem solution (c : ℝ) (hlo : (10 : ℝ) ≤ c) (hi : c ≤ (11 : ℝ)) :
  |(10 : ℝ) * ((2 : ℝ) * c / (21 : ℝ) - (1 : ℝ))| ≤ (10 / 21 : ℝ) := by
  grind
end P2MHole02_e6d09538

/-- Step 6 (riskiest): the deviation bound. For `c_e ∈ [10, 11]`,
`|ν_e| = |10 (2 c_e / 21 − 1)| ≤ 10/21` (equivalent to `−1/21 ≤ 2 c_e/21 − 1 ≤ 1/21`). -/
-- riskiest
lemma dev_bound (c : ℝ) (hlo : 10 ≤ c) (hi : c ≤ 11) :
    |10 * (2 * c / 21 - 1)| ≤ 10 / 21 := by
  (first | exact P2MHole02_e6d09538.solution c hlo hi | (apply P2MHole02_e6d09538.solution <;> assumption))

namespace P2MHole03_69ce5903
/-- The row of `incK k` at a left vertex `Sum.inl i`: every edge `e = (a, b)` with
`a = i` contributes `-1` (the tail), all other entries in the row are `0`, so the
row sum is `-k` (there are exactly `k` such edges, one per right vertex). -/
lemma sum_inl_row (k : ℕ) (i : Fin k) :
    (∑ e : Fin k × Fin k, (if i = e.1 then (-1 : ℝ) else 0)) = -↑k := by
  rw [Fintype.sum_prod_type]
  -- the inner sum over `b` is `k` copies of the `a`-dependent summand
  have hinner : (∑ a : Fin k, ∑ b : Fin k, (if i = a then (-1 : ℝ) else 0)) =
      (∑ a : Fin k, (↑k : ℝ) * (if i = a then (-1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro a _
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_neg]
  -- pull `k` out and use that only `a = i` contributes
  rw [hinner, ← Finset.mul_sum, Fintype.sum_ite_eq]
  ring

theorem solution (k : ℕ) (hk : (2 : ℕ) ^ (19 : ℕ) ≤ k) (i : Fin k) :
  let f := fun (x : KE k) => (2 : ℝ) / ((2 : ℝ) * ↑k);
  ((incK k)ᵀ *ᵥ f) (Sum.inl i) = (-1 : ℝ) := by
  simp [incK, kGraph, EffResSparsify.Sampling.WGraph.incidence, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  have hkpos : 0 < (k : ℝ) := by positivity
  rw [Fintype.sum_prod_type]
  -- the inner sum over `b` is `k` copies of the `a`-dependent summand
  have hinner : (∑ a : Fin k, ∑ b : Fin k, (if i = a then (-(2 / (2 * (↑k : ℝ)))) else 0)) =
      (∑ a : Fin k, (↑k : ℝ) * (if i = a then (-(2 / (2 * (↑k : ℝ)))) else 0)) := by
    apply Finset.sum_congr rfl
    intro a _
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_neg]
  -- pull `k` out and use that only `a = i` contributes
  rw [hinner, ← Finset.mul_sum, Fintype.sum_ite_eq]
  field_simp [hkpos.ne']
end P2MHole03_69ce5903

/-- Step 7: the `B⊤f` balance at a left vertex. The column `inl i` of the incidence matrix
of `K_{k,k}` has `−1` exactly on the `k` edges `(i, j)`; with `f = 2/n` constant,
`(B⊤f)(inl i) = −k · f = −1 = d_{inl i}`. -/
lemma inc_left (k : ℕ) (hk : 2 ^ 19 ≤ k) (i : Fin k) :
    let f : KE k → ℝ := fun _ => 2 / (2 * k : ℝ)
    ((incK k)ᵀ *ᵥ f) (Sum.inl i) = -1 := by
  (first | exact P2MHole03_69ce5903.solution k hk i | (apply P2MHole03_69ce5903.solution <;> assumption))

namespace P2MHole04_d57ad227
/-- The column of `B` at a right vertex: only the edges landing on it count. -/
lemma incK_inr (k : ℕ) (e : KE k) (j : Fin k) :
    (incK k) e (Sum.inr j) = if e.2 = j then (1 : ℝ) else 0 := by
  simp [incK, kGraph, EffResSparsify.Sampling.WGraph.incidence]
  · by_cases h : e.2 = j
    · simp [h]
    · have hn : ¬(j = e.2) := fun h' => h h'.symm
      simp [h, hn]

/-- The fiber `e.2 = j` is exactly the column `{(i, j) : i}`. -/
lemma colFiber (k : ℕ) (j : Fin k) :
    (Finset.univ : Finset (KE k)).filter (fun e : KE k => e.2 = j) =
      Finset.image (fun i : Fin k => (i, j)) (Finset.univ : Finset (Fin k)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · intro h
    exact ⟨e.1, by simp, Prod.ext rfl h.2.symm⟩
  · rintro ⟨a, _, rfl⟩
    simp

/-- The sum of the `if e.2 = j then 1 else 0` column is the number `k` of edges in it. -/
lemma colSum (k : ℕ) (j : Fin k) :
    (∑ e : KE k, (if e.2 = j then (1 : ℝ) else 0)) = (k : ℝ) := by
  have hinj : Set.InjOn (fun i : Fin k => (i, j)) (Finset.univ : Finset (Fin k)) := by
    intro i _ i2 _ h
    exact (Prod.ext_iff.mp h).1
  calc (∑ e : KE k, (if e.2 = j then (1 : ℝ) else 0))
    _ = (∑ e ∈ (Finset.univ : Finset (KE k)).filter (fun e : KE k => e.2 = j), (1 : ℝ)) := by
      simp
    _ = (∑ e ∈ (Finset.image (fun i : Fin k => (i, j)) (Finset.univ : Finset (Fin k))), (1 : ℝ)) := by
      rw [colFiber k j]
    _ = (∑ i ∈ (Finset.univ : Finset (Fin k)), (1 : ℝ)) := by
      rw [Finset.sum_image hinj]
    _ = (k : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The flow `f_e = 2/(2k)` sends exactly one unit of flow into every right vertex. -/
theorem solution (k : ℕ) (hk : (2 : ℕ) ^ (19 : ℕ) ≤ k) (j : Fin k) :
  let f := fun (x : KE k) => (2 : ℝ) / ((2 : ℝ) * ↑k);
  ((incK k)ᵀ *ᵥ f) (Sum.inr j) = (1 : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by
    have hpos : 0 < (2 : ℕ) ^ (19 : ℕ) := by
      apply Nat.pow_pos <;> norm_num
    exact mod_cast (Nat.le_trans hpos hk)
  calc ((incK k)ᵀ *ᵥ (fun (x : KE k) => (2 : ℝ) / ((2 : ℝ) * ↑k))) (Sum.inr j)
    _ = ∑ e : KE k, (incK k) e (Sum.inr j) * (2 / (2 * (k : ℝ))) := by
      simp [Matrix.transpose_apply, Matrix.mulVec_apply, dotProduct]
    _ = ∑ e : KE k, (2 / (2 * (k : ℝ))) * (if e.2 = j then (1 : ℝ) else 0) := by
      simp [incK_inr, mul_comm]
    _ = (2 / (2 * (k : ℝ))) * (∑ e : KE k, (if e.2 = j then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
    _ = (2 / (2 * (k : ℝ))) * (k : ℝ) := by
      rw [colSum k j]
    _ = 1 := by
      field_simp [hkpos]
end P2MHole04_d57ad227

/-- Step 8: the `B⊤f` balance at a right vertex: `(B⊤f)(inr j) = +k · f = 1 = d_{inr j}`. -/
lemma inc_right (k : ℕ) (hk : 2 ^ 19 ≤ k) (j : Fin k) :
    let f : KE k → ℝ := fun _ => 2 / (2 * k : ℝ)
    ((incK k)ᵀ *ᵥ f) (Sum.inr j) = 1 := by
  (first | exact P2MHole04_d57ad227.solution k hk j | (apply P2MHole04_d57ad227.solution <;> assumption))

/-- Lemma 4.14 (p. 50). On `K_{n/2,n/2}` (`n = 2k ≥ 2^20`), for costs `c ∈ [10, 11]^E`, the point
`f_e = 2/n`, `μ₀ = 21/n` is eligible, `B⊤f = d`, and the deviations `ν_e = 10(μ_e/μ₀ − 1)` satisfy
`|ν_e| ≤ 10/21 < 1/2` for every edge. -/
theorem solution (k : ℕ) (hk : 2 ^ 19 ≤ k) (c : KE k → ℝ) (hc : ∀ e, 10 ≤ c e ∧ c e ≤ 11) :
    let n : ℝ := 2 * k
    let f : KE k → ℝ := fun _ => 2 / n
    Eligible k f c (21 / n) ∧ (incK k)ᵀ *ᵥ f = demand k ∧
      (∀ e, |deviation (21 / n) f c e| ≤ 10 / 21) ∧ (10 : ℝ) / 21 < 1 / 2 := by
  let n : ℝ := 2 * k
  let f : KE k → ℝ := fun _ => 2 / n
  let μ₀ : ℝ := 21 / n
  have hn : 0 < n := mul_pos (by norm_num) (k0 k hk)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mu_pos k hk
  · intro e
    exact fp_pos k hk
  · intro e
    linarith [hc e]
  · intro e
    have h := cost_bound (c e) n hn (hc e).1 (hc e).2
    rw [show f e * c e = 2 * c e / n from (fc_mu n (c e) hn).2]
    exact h
  · have hinc : (incK k)ᵀ *ᵥ f = demand k := by
      funext u
      match u with
      | Sum.inl i => simpa [demand] using inc_left k hk i
      | Sum.inr j => simpa [demand] using inc_right k hk j
    have hr : DenseMatching.IPM.residual k f = 0 := by
      unfold DenseMatching.IPM.residual
      ext u
      rw [hinc]
      simp
    have hpin : pinvNormSq k f c (DenseMatching.IPM.residual k f) = 0 := by
      rw [hr]
      simp [pinvNormSq]
    have hb : 0 ≤ 1 / 10 ^ 8 * (21 / n) := le_of_lt (mul_pos (by norm_num) (mu_pos k hk))
    have hf : pinvNormSq k f c (DenseMatching.IPM.residual k f) ≤ 1 / 10 ^ 8 * (21 / n) := by
      rw [hpin]
      exact hb
    exact hf
  · apply funext
    intro u
    match u with
    | Sum.inl i => simpa [demand] using inc_left k hk i
    | Sum.inr j => simpa [demand] using inc_right k hk j
  · intro e
    have h := dev_bound (c e) (hc e).1 (hc e).2
    rw [deviation, show f e * c e / (21 / n) = 2 * c e / 21 from (fc_mu n (c e) hn).1]
    exact h
  · norm_num
