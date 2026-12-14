-- Prove2me | solution 1 for PerishableInventory.clearing_cycles_menu
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:09:13.851318+00:00
-- url     : https://prove2.me/submissions/6abdc848-0333-493f-955f-28b421029764

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_bb.hex_ae.Thm_PerishableInventory_clearing_cycle_lower_bound
import Theorems.hex_74.hex_40.Thm_PerishableInventory_cycle_restart_stationary
import Theorems.hex_5f.hex_94.Thm_PerishableInventory_stationary_policy_admissible
import Theorems.hex_9e.hex_de.Thm_PerishableInventory_clearing_cycle_facts
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! # Shared base for Lemma 1 (Clearing Cycles)

Pathwise facts about the FIFO dynamics (nonnegativity, stock bounds, the reset at a clearing
demand, the restart after it, dependence on a prefix), measurability of the dynamics as functions
of the demand and target sequences, and the canonical form of a cycle policy used by the
stationary construction. All names carry the prefix `l1_`. -/

/-! ## Nonnegativity and the stock after ordering -/

lemma l1_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma l1_postOrder_nonneg (m : ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (r : ℝ) (k : ℕ) :
    0 ≤ postOrder m x r k := by
  unfold postOrder
  split_ifs
  · exact add_nonneg (hx k) (le_max_left _ _)
  · exact hx k

lemma l1_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k :=
  l1_postOrder_nonneg m _ (l1_preInv_nonneg m d y t) _ k

lemma l1_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (l1_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma l1_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => l1_postInv_nonneg m d y t k)

lemma l1_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma l1_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

/-- Stock after ordering is `max I_t y_t`. -/
lemma l1_stock_eq (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
  l1_sum_postOrder m hm _ _

/-- The on-hand inventory at the start of a period is at most the previous stock after ordering. -/
lemma l1_onhand_succ_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y (t + 1) k ≤ stockAfterOrder m d y t := by
  simp only [preInv]
  exact l1_sum_age m hm _ (fun k => l1_postInv_nonneg m d y t k) (d t)

/-- With targets at most `z`, the on-hand inventory stays at most `max 0 z`. -/
lemma l1_onhand_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hy : ∀ t, y t ≤ z) (t : ℕ) :
    ∑ k ∈ Finset.range m, preInv m d y t k ≤ max 0 z := by
  induction t with
  | zero => simp [preInv]
  | succ t ih =>
    refine (l1_onhand_succ_le m hm d y t).trans ?_
    rw [l1_stock_eq m hm]
    exact max_le ih ((hy t).trans (le_max_right _ _))

/-- Under targets at most `z ≥ 0`, the stock after ordering lies in `[y_t, z]`. -/
lemma l1_stock_bounds (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hy : ∀ t, y t ≤ z) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ z := by
  rw [l1_stock_eq m hm]
  have := l1_onhand_le m hm d y z hy t
  rw [max_eq_right hz] at this
  exact ⟨le_max_right _ _, max_le this (hy t)⟩

/-- A target is never above the stock after ordering. -/
lemma l1_target_le_stock (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t := by
  rw [l1_stock_eq m hm]; exact le_max_right _ _

/-! ## The reset at a clearing demand and the restart after it -/

/-- If demand covers the whole stock after ordering, the next period starts empty. -/
lemma l1_reset (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) (hc : stockAfterOrder m d y t ≤ d t) :
    preInv m d y (t + 1) = fun _ => 0 := by
  funext k
  simp only [preInv, ageStock]
  split_ifs with hk
  · unfold leftover
    have hsum : ∑ j ∈ Finset.range (k + 1 + 1), postOrder m (preInv m d y t) (y t) j ≤ d t := by
      refine le_trans ?_ hc
      unfold stockAfterOrder postInv
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun j _ _ => l1_postInv_nonneg m d y t j)
    rw [max_eq_left (by linarith)]
    exact le_antisymm (min_le_right _ _)
      (le_min (l1_postInv_nonneg m d y t (k + 1)) le_rfl)
  · rfl

/-- A store that is empty at the start of period `j` runs from then on like a store that starts
empty at date `0` and faces the shifted demands and targets. -/
lemma l1_preInv_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0) :
    ∀ k, preInv m d y (j + k) = preInv m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  intro k
  induction k with
  | zero => simpa [preInv] using h0
  | succ k ih =>
    rw [show j + (k + 1) = (j + k) + 1 by omega]
    simp only [preInv]
    rw [ih]

lemma l1_postInv_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    postInv m d y (j + k) = postInv m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  simp only [postInv]
  rw [l1_preInv_shift m d y j h0 k]

lemma l1_stock_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    stockAfterOrder m d y (j + k) =
      stockAfterOrder m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold stockAfterOrder
  rw [l1_postInv_shift m d y j h0 k]

lemma l1_expiry_shift (m : ℕ) (d y : ℕ → ℝ) (j : ℕ) (h0 : preInv m d y j = fun _ => 0)
    (k : ℕ) :
    expiry m d y (j + k) = expiry m (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold expiry
  rw [l1_postInv_shift m d y j h0 k]

lemma l1_periodCost_shift (m : ℕ) (h p w : ℝ) (d y : ℕ → ℝ) (j : ℕ)
    (h0 : preInv m d y j = fun _ => 0) (k : ℕ) :
    periodCost m h p w d y (j + k) =
      periodCost m h p w (fun i => d (j + i)) (fun i => y (j + i)) k := by
  unfold periodCost
  rw [l1_stock_shift m d y j h0 k, l1_expiry_shift m d y j h0 k]

/-! ## Dependence on a prefix -/

lemma l1_preInv_congr (m : ℕ) (d d' y y' : ℕ → ℝ) (t : ℕ) (hd : ∀ i < t, d i = d' i)
    (hy : ∀ i < t, y i = y' i) : preInv m d y t = preInv m d' y' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih (fun i hi => hd i (by omega)) (fun i hi => hy i (by omega)),
      hd t (by omega), hy t (by omega)]

lemma l1_periodCost_congr (m : ℕ) (h p w : ℝ) (d d' y y' : ℕ → ℝ) (t : ℕ)
    (hd : ∀ i ≤ t, d i = d' i) (hy : ∀ i ≤ t, y i = y' i) :
    periodCost m h p w d y t = periodCost m h p w d' y' t := by
  have hp : preInv m d y t = preInv m d' y' t :=
    l1_preInv_congr m d d' y y' t (fun i hi => hd i hi.le) (fun i hi => hy i hi.le)
  have hq : postInv m d y t = postInv m d' y' t := by
    simp only [postInv]; rw [hp, hy t le_rfl]
  unfold periodCost stockAfterOrder expiry
  rw [hq, hd t le_rfl]

/-! ## Measurability of the dynamics in the demand and target sequences -/

lemma l1_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma l1_postOrder_fun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2) :=
  measurable_pi_lambda _ (fun j => l1_postOrder_meas m j)

lemma l1_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma l1_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (l1_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (l1_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

/-- `preInv` is jointly measurable in the demand and target sequences. -/
lemma l1_preInv_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => preInv m q.1 q.2 t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    exact (l1_age_meas m).comp (ih.prodMk (((measurable_pi_apply t).comp measurable_snd).prodMk
      ((measurable_pi_apply t).comp measurable_fst)))

lemma l1_postInv_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => postInv m q.1 q.2 t) :=
  (l1_postOrder_fun_meas m).comp ((l1_preInv_seq_meas m t).prodMk
    ((measurable_pi_apply t).comp measurable_snd))

lemma l1_stock_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => stockAfterOrder m q.1 q.2 t) :=
  Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp (l1_postInv_seq_meas m t))

lemma l1_expiry_seq_meas (m t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => expiry m q.1 q.2 t) :=
  (l1_leftover_meas 0).comp ((l1_postInv_seq_meas m t).prodMk
    ((measurable_pi_apply t).comp measurable_fst))

/-- The cost of period `t` is jointly measurable in the demand and target sequences. -/
lemma l1_periodCost_seq_meas (m : ℕ) (h p w : ℝ) (t : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => periodCost m h p w q.1 q.2 t) := by
  unfold periodCost
  have hY := l1_stock_seq_meas m t
  have hD : Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => q.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  exact ((measurable_const.mul (measurable_const.max (hY.sub hD))).add
    (measurable_const.mul (measurable_const.max (hD.sub hY)))).add
    (measurable_const.mul (l1_expiry_seq_meas m t))

/-- Measurability of the dynamics of a policy with respect to the information of its period. -/
lemma l1_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (l1_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma l1_stock_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  show Measurable[T.𝓕 t] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) (π.y t ω) k)
  exact (Finset.measurable_sum _ (fun k _ => l1_postOrder_meas m k)).comp
    ((l1_preInv_meas T π m t).prodMk (π.adapted t))

lemma l1_D_meas {μ : Measure ℝ} (T : DemandEnv μ) (t : ℕ) : Measurable (T.D t) :=
  (T.meas t).mono (T.𝓕.le (t + 1)) le_rfl

lemma l1_periodCost_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (h p w : ℝ)
    (t : ℕ) :
    Measurable (fun ω => periodCost m h p w (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  have hD : Measurable (fun ω => (fun k => T.D k ω)) :=
    measurable_pi_lambda _ (fun k => l1_D_meas T k)
  have hy : Measurable (fun ω => (fun k => π.y k ω)) :=
    measurable_pi_lambda _ (fun k => (π.adapted k).mono (T.𝓕.le k) le_rfl)
  have hc := (l1_periodCost_seq_meas m h p w t).comp (hD.prodMk hy)
  exact hc

/-! ## Clearing lengths -/

theorem l1_CL_shift (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength (fun i => ξ (k + i)) z 0 = clearingLength ξ z k := by
  unfold clearingLength
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [show k + (0 + N - 1) = k + N - 1 by omega]⟩

/-- `t < N` exactly when some draw clears and none of the first `t` draws does. -/
theorem l1_lt_CL_iff (ξ : ℕ → ℝ) (z : ℝ) (t : ℕ) :
    t < clearingLength ξ z 0 ↔ (∃ j, z ≤ ξ j) ∧ ∀ i < t, ξ i < z := by
  unfold clearingLength
  constructor
  · intro ht
    have hne : {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at ht
      omega
    obtain ⟨N, hN⟩ := hne
    refine ⟨⟨N - 1, by simpa using hN.2⟩, fun i hi => ?_⟩
    by_contra hc
    push Not at hc
    have hmem : i + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)} := ⟨by omega, by simpa using hc⟩
    have := Nat.sInf_le hmem
    omega
  · rintro ⟨⟨j, hj⟩, hlt⟩
    set S := {N : ℕ | 1 ≤ N ∧ z ≤ ξ (0 + N - 1)} with hS
    have hne : S.Nonempty := ⟨j + 1, by omega, by simpa using hj⟩
    obtain ⟨h1, h2⟩ : sInf S ∈ S := Nat.sInf_mem hne
    by_contra hc
    push Not at hc
    have h3 := hlt (sInf S - 1) (by omega)
    have e : 0 + sInf S - 1 = sInf S - 1 := by omega
    rw [e] at h2
    linarith

/-! ## Canonical form of a cycle policy

A canonical policy is a family `f k : (history) → [0, 1] → ℝ`. On the canonical sample space
`ℕ → ℝ × [0, 1]`, date `k` carries a demand `(ω k).1` and a uniform draw `(ω k).2`; the target on
date `k` is `f k (history before k) (ω k).2`, where the history records (target, demand) on the
dates `i < k` and `(0, 0)` after. -/

/-- Canonical history before date `k`. -/
noncomputable def l1_hist (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω : ℕ → ℝ × unitInterval) : ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ => (0, 0)
  | k + 1 => Function.update (l1_hist f ω k) k (f k (l1_hist f ω k) (ω k).2, (ω k).1)

/-- Canonical target on date `k`. -/
noncomputable def l1_target (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ)
    (ω : ℕ → ℝ × unitInterval) (k : ℕ) : ℝ :=
  f k (l1_hist f ω k) (ω k).2

/-- The canonical product law: independent dates, each with a demand of law `μ` and an
independent uniform draw. -/
noncomputable def l1_P (μ : Measure ℝ) : Measure (ℕ → ℝ × unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => μ.prod (volume : Measure unitInterval))

/-- Expected cost through the first clearing demand (at least `z`) of the canonical policy `f`,
starting from an empty store. -/
noncomputable def l1_cyc (μ : Measure ℝ) (m : ℕ) (h p w z : ℝ)
    (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => (ω k).1) z 0),
    ENNReal.ofReal (periodCost m h p w (fun k => (ω k).1) (l1_target f ω) t) ∂(l1_P μ)

instance l1_P_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (l1_P μ) := by
  unfold l1_P; infer_instance

lemma l1_hist_lt (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (ω : ℕ → ℝ × unitInterval) :
    ∀ k i, i < k → l1_hist f ω k i = (l1_target f ω i, (ω i).1) := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [l1_hist]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [Function.update_of_ne (by omega), ih i h]
    · subst h; rw [Function.update_self]; rfl

lemma l1_hist_ge (f : ℕ → (ℕ → ℝ × ℝ) → unitInterval → ℝ) (ω : ℕ → ℝ × unitInterval) :
    ∀ k i, k ≤ i → l1_hist f ω k i = (0, 0) := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    simp only [l1_hist]
    rw [Function.update_of_ne (by omega), ih i (by omega)]

/-- Cost of period `t` of a stationary policy. -/
noncomputable def l1t_c {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (t : ℤ)
    (ω : π.Ω) : ℝ :=
  h * max 0 (π.stock t ω - π.D t ω) + p * max 0 (π.D t ω - π.stock t ω) + w * π.expiryAt t ω

/-- The cost of a period as a function of (pre-order stock, target, demand). -/
noncomputable def l1t_Phi (m : ℕ) (h p w : ℝ) (q : (ℕ → ℝ) × ℝ × ℝ) : ℝ :=
  h * max 0 (∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k - q.2.2) +
    p * max 0 (q.2.2 - ∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k) +
    w * leftover (postOrder m q.1 q.2.1) q.2.2 0

lemma l1t_Phi_meas (m : ℕ) (h p w : ℝ) : Measurable (l1t_Phi m h p w) := by
  unfold l1t_Phi
  have hpo : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => postOrder m q.1 q.2.1) :=
    measurable_pi_lambda _ (fun j => (l1_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  have hS : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ =>
      ∑ k ∈ Finset.range m, postOrder m q.1 q.2.1 k) :=
    Finset.measurable_sum _ (fun k _ => (l1_postOrder_meas m k).comp
      (measurable_fst.prodMk measurable_snd.fst))
  have hd : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => q.2.2) := measurable_snd.snd
  have hE : Measurable (fun q : (ℕ → ℝ) × ℝ × ℝ => leftover (postOrder m q.1 q.2.1) q.2.2 0) :=
    (l1_leftover_meas 0).comp (hpo.prodMk hd)
  exact ((measurable_const.mul (measurable_const.max (hS.sub hd))).add
    (measurable_const.mul (measurable_const.max (hd.sub hS)))).add (measurable_const.mul hE)

lemma l1t_c_eq {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (t : ℤ) :
    (fun ω => ENNReal.ofReal (l1t_c h p w π t ω)) =
      (fun ω => ENNReal.ofReal (l1t_Phi m h p w (π.x t ω, π.y t ω, π.D t ω))) := by
  funext ω
  rfl

lemma l1t_c_meas {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (fun ω => ENNReal.ofReal (l1t_c h p w π t ω)) := by
  have hx : Measurable (π.x t) := (π.meas_x t).mono (π.𝓕.le t) le_rfl
  have hy : Measurable (π.y t) := (π.meas_y t).mono (π.𝓕.le t) le_rfl
  have hD : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  rw [l1t_c_eq]
  exact ENNReal.measurable_ofReal.comp ((l1t_Phi_meas m h p w).comp (hx.prodMk (hy.prodMk hD)))

/-- Stationarity: every period has the same expected cost. -/
lemma l1t_stat_cost {μ : Measure ℝ} {m : ℕ} (h p w : ℝ) (π : StationaryPolicy μ m) (t : ℤ) :
    ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π t ω) ∂π.P =
      ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π 0 ω) ∂π.P := by
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hΦ : Measurable (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΦ0 : Measurable (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΨ : Measurable (fun z : ℤ → (ℕ → ℝ) × ℝ × ℝ => ENNReal.ofReal (l1t_Phi m h p w (z 0))) :=
    ENNReal.measurable_ofReal.comp ((l1t_Phi_meas m h p w).comp (measurable_pi_apply 0))
  have h1 : ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π t ω) ∂π.P =
      ∫⁻ z, ENNReal.ofReal (l1t_Phi m h p w (z 0))
        ∂(π.P.map (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω))) := by
    rw [lintegral_map hΨ hΦ]
    simp only [zero_add]
    rfl
  rw [h1, π.stationary t, lintegral_map hΨ hΦ0]
  rfl

/-- (gap a1) The long-run average of a stationary policy is its cost per period. -/
theorem l1t_avg {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (h p w : ℝ)
    (π : StationaryPolicy μ m) :
    limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
        ENNReal.ofReal (h * max 0 (π.stock (t : ℤ) ω - π.D (t : ℤ) ω) +
          p * max 0 (π.D (t : ℤ) ω - π.stock (t : ℤ) ω) + w * π.expiryAt (t : ℤ) ω) ∂π.P) atTop
      ≤ ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π 0 ω) ∂π.P := by
  have hn : ∀ n : ℕ, ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal (l1t_c h p w π (t : ℤ) ω) ∂π.P
      = n * ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π 0 ω) ∂π.P := by
    intro n
    rw [lintegral_finsetSum _ (fun t _ => l1t_c_meas h p w π _)]
    simp only [l1t_stat_cost h p w π]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine Filter.limsup_le_of_le (h := ?_)
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn1 => ?_⟩
  have e := hn n
  simp only [l1t_c] at e
  rw [e, ENNReal.inv_mul_cancel_left (by exact_mod_cast (show n ≠ 0 by omega))
    (ENNReal.natCast_ne_top n)]
  exact le_rfl

/-! ## The cost per period of a stationary policy -/

lemma l1t_freeze {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {V : Ω → β} (hX : Measurable X) (hV : Measurable V)
    (hind : IndepFun X V P) (F : ℝ × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

lemma l1t_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

lemma l1t_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- `g` is Lipschitz with constant `h + p`. -/
lemma l1t_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (l1t_int_mis μ hint h p s) (l1t_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := l1t_max0_lip (s - x) (t - x)
    have k2 := l1t_max0_lip (x - s) (x - t)
    have e1 : (s - x) - (t - x) = s - t := by ring
    have e2 : (x - s) - (x - t) = -(s - t) := by ring
    rw [e1] at k1
    rw [e2, abs_neg] at k2
    have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
        h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
    rw [e3]
    calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
          abs_add_le _ _
      _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
      _ ≤ h * |s - t| + p * |s - t| := by gcongr
      _ = (h + p) * |s - t| := by ring
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |s - t|)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at this
  simpa using this

lemma l1t_stock_meas {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable[π.𝓕 t] (π.stock t) :=
  (Finset.measurable_sum _ (fun k _ => l1_postOrder_meas m k)).comp
    ((π.meas_x t).prodMk (π.meas_y t))

/-- Every bucket of the pre-order stock of a stationary policy is nonnegative. -/
lemma l1t_x_nonneg_aux {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    ∀ n k : ℕ, m ≤ k + 1 + n → ∀ t ω, 0 ≤ π.x t ω k := by
  intro n
  induction n with
  | zero =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    split_ifs with hk1
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih (k + 1) (by omega) _ _) (le_max_left _ _)
      · exact ih (k + 1) (by omega) _ _
    · exact le_rfl

/-- (gap a2) The cost per period is `E g(Y₀) + w V`. -/
theorem l1t_cost_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {m : ℕ} (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (z : ℝ) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ z) :
    ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π 0 ω) ∂π.P =
      ENNReal.ofReal (∫ ω, mismatch μ h p (π.stock 0 ω) ∂π.P + w * π.meanExpiry) := by
  have hx : ∀ ω j, 0 ≤ π.x 0 ω j := fun ω j => l1t_x_nonneg_aux π m j (by omega) 0 ω
  have hv : ∀ ω k, 0 ≤ postOrder m (π.x 0 ω) (π.y 0 ω) k :=
    fun ω k => l1_postOrder_nonneg m _ (hx ω) _ k
  have hE0 : ∀ ω, 0 ≤ π.expiryAt 0 ω := fun ω => le_min (hv ω 0) (le_max_left _ _)
  have hEz : ∀ ω, π.expiryAt 0 ω ≤ z := by
    intro ω
    have h1 : π.expiryAt 0 ω ≤ postOrder m (π.x 0 ω) (π.y 0 ω) 0 := min_le_left _ _
    have h2 : postOrder m (π.x 0 ω) (π.y 0 ω) 0 ≤ π.stock 0 ω :=
      Finset.single_le_sum (f := fun k => postOrder m (π.x 0 ω) (π.y 0 ω) k)
        (fun k _ => hv ω k) (Finset.mem_range.2 (by omega))
    linarith [(hY 0 ω).2]
  have hYm0 : Measurable[π.𝓕 0] (π.stock 0) := l1t_stock_meas π 0
  have hYm : Measurable (π.stock 0) := hYm0.mono (π.𝓕.le 0) le_rfl
  have hDm : Measurable (π.D 0) := (π.meas_D 0).mono (π.𝓕.le _) le_rfl
  have hxm : Measurable (π.x 0) := (π.meas_x 0).mono (π.𝓕.le 0) le_rfl
  have hym : Measurable (π.y 0) := (π.meas_y 0).mono (π.𝓕.le 0) le_rfl
  have hEm : Measurable (π.expiryAt 0) := by
    have hpo : Measurable (fun ω => postOrder m (π.x 0 ω) (π.y 0 ω)) :=
      measurable_pi_lambda _ (fun j => (l1_postOrder_meas m j).comp (hxm.prodMk hym))
    exact (l1_leftover_meas 0).comp (hpo.prodMk hDm)
  have hgm : ∀ y, 0 ≤ mismatch μ h p y := fun y => integral_nonneg (fun x =>
    add_nonneg (mul_nonneg hh.le (le_max_left _ _)) (mul_nonneg hp.le (le_max_left _ _)))
  -- split the cost
  have hsplit : ∀ ω, ENNReal.ofReal (l1t_c h p w π 0 ω) =
      ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) + p * max 0 (π.D 0 ω - π.stock 0 ω)) +
        ENNReal.ofReal (w * π.expiryAt 0 ω) := by
    intro ω
    unfold l1t_c
    exact ENNReal.ofReal_add (add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _))) (mul_nonneg hw (hE0 ω))
  have hF : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (q.1 - q.2) + p * max 0 (q.2 - q.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hm1 : Measurable (fun ω => ENNReal.ofReal (h * max 0 (π.stock 0 ω - π.D 0 ω) +
      p * max 0 (π.D 0 ω - π.stock 0 ω))) := hF.comp (hYm.prodMk hDm)
  rw [lintegral_congr (fun ω => hsplit ω), lintegral_add_left hm1]
  -- the holding and lost-sales part: freeze the stock, which is independent of `D 0`
  have hind : IndepFun (π.stock 0) (π.D 0) π.P := by
    have h1 : Indep (MeasurableSpace.comap (π.D 0) inferInstance)
        (MeasurableSpace.comap (π.stock 0) inferInstance) π.P :=
      indep_of_indep_of_le_right (π.indep 0) hYm0.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hfr := l1t_freeze hYm hDm hind _ hF
  rw [π.law 0] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (l1t_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
        (mul_nonneg hp.le (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]
  -- integrability of `g(Y_0)` and of the expiry
  have hgc : Continuous (fun s => mismatch μ h p s) :=
    (LipschitzWith.of_dist_le' (K := h + p) (fun s t => by
      simpa only [Real.dist_eq] using l1t_mis_lip μ hint h p hh.le hp.le s t)).continuous
  have hgi : Integrable (fun ω => mismatch μ h p (π.stock 0 ω)) π.P := by
    refine Integrable.of_bound (hgc.measurable.comp hYm).aestronglyMeasurable
      (|mismatch μ h p 0| + (h + p) * z) (Eventually.of_forall (fun ω => ?_))
    have h1 := l1t_mis_lip μ hint h p hh.le hp.le (π.stock 0 ω) 0
    have h2 := hY 0 ω
    rw [sub_zero, abs_of_nonneg h2.1] at h1
    have h3 : (h + p) * π.stock 0 ω ≤ (h + p) * z := mul_le_mul_of_nonneg_left h2.2 (by linarith)
    have h4 := abs_sub_abs_le_abs_sub (mismatch μ h p (π.stock 0 ω)) (mismatch μ h p 0)
    rw [Real.norm_eq_abs]
    show |mismatch μ h p (π.stock 0 ω)| ≤ _
    linarith
  have hEi : Integrable (π.expiryAt 0) π.P := by
    refine Integrable.of_bound hEm.aestronglyMeasurable z (Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hE0 ω)]
    exact hEz ω
  have hV0 : 0 ≤ π.meanExpiry := integral_nonneg hE0
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall (fun ω => hgm _)),
    ← ofReal_integral_eq_lintegral_ofReal (hEi.const_mul w)
      (Eventually.of_forall (fun ω => mul_nonneg hw (hE0 ω))),
    integral_const_mul, ← ENNReal.ofReal_add (integral_nonneg (fun ω => hgm _))
      (mul_nonneg hw (integral_nonneg hE0))]
  rfl

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hA : MeasurableSet A) (hAne : A.Nonempty) (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) :
    (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) =
      μ (Set.Ici (nvTarget μ h p)) *
        ⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A),
          ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
            ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ∧
    ∀ ε : ℝ, 0 < ε → ∃ π : StationaryPolicy μ m,
      (∀ t ω, π.y t ω ∈ A ∧ 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) ∧
      limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
          ENNReal.ofReal (h * max 0 (π.stock (t : ℤ) ω - π.D (t : ℤ) ω) +
            p * max 0 (π.D (t : ℤ) ω - π.stock (t : ℤ) ω) + w * π.expiryAt (t : ℤ) ω) ∂π.P) atTop ≤
        (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) +
          ENNReal.ofReal ε ∧
      ENNReal.ofReal (∫ ω, mismatch μ h p (π.stock 0 ω) ∂π.P + w * π.meanExpiry) ≤
        (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) +
          ENNReal.ofReal ε := by
  set z := nvTarget μ h p with hzdef
  set α := μ (Set.Ici z) with hαdef
  set Opt := (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A),
    avgCost S m h p w π.y) with hOpt
  set cyc : (S : DemandEnv μ) → Policy S → ℝ≥0∞ := fun S π =>
    ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) z 0),
      ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P with hcyc
  set Cyc := ⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), cyc S π with hCyc
  -- every restricted policy gives a stationary policy and an admissible policy of cost α * cycle
  have hstep : ∀ (S : DemandEnv μ) (π : Policy S), (∀ t ω, π.y t ω ∈ A) →
      ∃ π' : StationaryPolicy μ m,
        (∀ t ω, π'.y t ω ∈ A ∧ 0 ≤ π'.stock t ω ∧ π'.stock t ω ≤ z) ∧
        ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π' 0 ω) ∂π'.P = α * cyc S π ∧ Opt ≤ α * cyc S π := by
    intro S π hy
    obtain ⟨π', hπ', hc⟩ := cycle_restart_stationary μ hμ hint m hm h p w hh hp hw hz A hA hAz
      S π hy
    obtain ⟨S'', π'', hy'', havg⟩ := stationary_policy_admissible μ hμ hint m hm h p w hh hp hw hz
      A hAz π' hπ'
    refine ⟨π', hπ', hc, ?_⟩
    calc Opt ≤ avgCost S'' m h p w π''.y := iInf_le_of_le S'' (iInf_le_of_le π'' (iInf_le _ hy''))
      _ ≤ _ := havg
      _ = α * cyc S π := hc
  have hlow : α * Cyc ≤ Opt := by
    refine le_iInf (fun S => le_iInf (fun π => le_iInf (fun hy => ?_)))
    exact clearing_cycle_lower_bound μ hμ hint m hm h p w hh hp hw hz A hAz S π hy
  obtain ⟨S0⟩ := demandEnv_nonempty μ
  have hα0 : α ≠ 0 := by
    have ha : h / (p + h) ≤ α.toReal :=
      (clearing_cycle_facts μ hμ hint m hm h p w hh hp hw hz S0).1
    intro h0
    rw [h0, ENNReal.toReal_zero] at ha
    have : 0 < h / (p + h) := div_pos hh (by linarith)
    linarith
  have hαtop : α ≠ ⊤ := measure_ne_top μ _
  have hmulinf : α * Cyc =
      ⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), α * cyc S π := by
    rw [hCyc, ENNReal.mul_iInf_of_ne hα0 hαtop]
    refine iInf_congr (fun S => ?_)
    rw [ENNReal.mul_iInf_of_ne hα0 hαtop]
    refine iInf_congr (fun π => ?_)
    rw [ENNReal.mul_iInf_of_ne hα0 hαtop]
  have hup : Opt ≤ α * Cyc := by
    rw [hmulinf]
    refine le_iInf (fun S => le_iInf (fun π => le_iInf (fun hy => ?_)))
    obtain ⟨_, _, _, hle⟩ := hstep S π hy
    exact hle
  have heq : Opt = α * Cyc := le_antisymm hup hlow
  refine ⟨heq, fun ε hε => ?_⟩
  -- a restricted policy whose cycle cost is within `ε / α` of the infimum
  have hfind : ∃ (S : DemandEnv μ) (π : Policy S), (∀ t ω, π.y t ω ∈ A) ∧
      α * cyc S π ≤ Opt + ENNReal.ofReal ε := by
    by_cases hO : Opt = ⊤
    · obtain ⟨a, ha⟩ := hAne
      refine ⟨S0, ⟨fun _ _ => a, fun t => measurable_const⟩, fun _ _ => ha, ?_⟩
      rw [hO, top_add]
      exact le_top
    · have hlt : Opt < Opt + ENNReal.ofReal ε :=
        ENNReal.lt_add_right hO (ENNReal.ofReal_pos.2 hε).ne'
      have hlt' : (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A),
          α * cyc S π) < Opt + ENNReal.ofReal ε := by
        rw [← hmulinf, ← heq]; exact hlt
      obtain ⟨S, hS⟩ := iInf_lt_iff.1 hlt'
      obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hS
      obtain ⟨hy, hlt2⟩ := iInf_lt_iff.1 hπ
      exact ⟨S, π, hy, hlt2.le⟩
  obtain ⟨S, π, hy, hle⟩ := hfind
  obtain ⟨π', hπ', hc, -⟩ := hstep S π hy
  refine ⟨π', hπ', ?_, ?_⟩
  · calc _ ≤ ∫⁻ ω, ENNReal.ofReal (l1t_c h p w π' 0 ω) ∂π'.P := l1t_avg h p w π'
      _ = α * cyc S π := hc
      _ ≤ _ := hle
  · rw [← l1t_cost_eq hint hm h p w hh hp hw z π' (fun t ω => (hπ' t ω).2), hc]
    exact hle
