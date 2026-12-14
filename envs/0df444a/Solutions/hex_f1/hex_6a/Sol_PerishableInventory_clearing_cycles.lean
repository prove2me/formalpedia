-- Prove2me | solution 1 for PerishableInventory.clearing_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:10:37.565527+00:00
-- url     : https://prove2.me/submissions/87a674ae-3254-46ce-addb-af47ccb7346b

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_fc.hex_83.Thm_PerishableInventory_clearing_cycles_menu
import Theorems.hex_fe.hex_54.Thm_PerishableInventory_newsvendor_cap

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

/-! ## Clamping targets at zero does not change the dynamics -/

/-- With nonnegative on-hand stock, a target and its positive part order the same amount. -/
lemma l1t_postOrder_clamp (m : ℕ) (x : ℕ → ℝ) (hx : 0 ≤ ∑ j ∈ Finset.range m, x j) (r : ℝ) :
    postOrder m x (max 0 r) = postOrder m x r := by
  funext k
  unfold postOrder
  split_ifs
  · congr 1
    rcases le_total 0 r with hr | hr
    · rw [max_eq_right hr]
    · rw [max_eq_left hr, max_eq_left (by linarith), max_eq_left (by linarith)]
  · rfl

lemma l1t_preInv_clamp (m : ℕ) (d y : ℕ → ℝ) :
    ∀ t, preInv m d (fun k => max 0 (y k)) t = preInv m d y t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [preInv]
    rw [ih, l1t_postOrder_clamp m _
      (Finset.sum_nonneg (fun k _ => l1_preInv_nonneg m d y t k))]

lemma l1t_postInv_clamp (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) :
    postInv m d (fun k => max 0 (y k)) t = postInv m d y t := by
  simp only [postInv]
  rw [l1t_preInv_clamp, l1t_postOrder_clamp m _
    (Finset.sum_nonneg (fun k _ => l1_preInv_nonneg m d y t k))]

lemma l1t_stock_clamp (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) :
    stockAfterOrder m d (fun k => max 0 (y k)) t = stockAfterOrder m d y t := by
  unfold stockAfterOrder
  rw [l1t_postInv_clamp]

lemma l1t_periodCost_clamp (m : ℕ) (h p w : ℝ) (d y : ℕ → ℝ) (t : ℕ) :
    periodCost m h p w d (fun k => max 0 (y k)) t = periodCost m h p w d y t := by
  unfold periodCost expiry
  rw [l1t_stock_clamp, l1t_postInv_clamp]

/-- The policy that requests the positive part of the targets of `π`. -/
noncomputable def l1t_clampPol {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) : Policy S where
  y t ω := max 0 (π.y t ω)
  adapted t := measurable_const.max (π.adapted t)

lemma l1t_clampPol_cost {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (m : ℕ) (h p w : ℝ)
    (ω : S.Ω) (t : ℕ) :
    periodCost m h p w (fun k => S.D k ω) (fun k => (l1t_clampPol π).y k ω) t =
      periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t :=
  l1t_periodCost_clamp m h p w _ (fun k => π.y k ω) t

lemma l1t_clampPol_stock {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (m : ℕ)
    (ω : S.Ω) (t : ℕ) :
    stockAfterOrder m (fun k => S.D k ω) (fun k => (l1t_clampPol π).y k ω) t =
      stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t :=
  l1t_stock_clamp m _ (fun k => π.y k ω) t

lemma l1t_clampPol_avg {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (m : ℕ) (h p w : ℝ) :
    avgCost S m h p w (l1t_clampPol π).y = avgCost S m h p w π.y := by
  unfold avgCost
  simp only [l1t_clampPol_cost]

lemma l1t_clampPol_mem {μ : Measure ℝ} {S : DemandEnv μ} (π : Policy S) (m : ℕ) (hm : 1 ≤ m)
    (z : ℝ) (hz : 0 ≤ z)
    (hst : ∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t ≤ z) :
    ∀ t ω, (l1t_clampPol π).y t ω ∈ Set.Icc 0 z := by
  intro t ω
  exact ⟨le_max_left _ _, max_le hz ((l1_target_le_stock m hm _ (fun k => π.y k ω) t).trans
    (hst t ω))⟩

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) :
    optCost μ m h p w = μ (Set.Ici (nvTarget μ h p)) *
      ⨅ (S : DemandEnv μ) (π : Policy S)
        (_ : ∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t ≤ nvTarget μ h p),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ∧
    ∀ ε : ℝ, 0 < ε → ∃ π : StationaryPolicy μ m,
      (∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) ∧
      limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
          ENNReal.ofReal (h * max 0 (π.stock (t : ℤ) ω - π.D (t : ℤ) ω) +
            p * max 0 (π.D (t : ℤ) ω - π.stock (t : ℤ) ω) + w * π.expiryAt (t : ℤ) ω) ∂π.P) atTop ≤
        optCost μ m h p w + ENNReal.ofReal ε ∧
      ENNReal.ofReal (∫ ω, mismatch μ h p (π.stock 0 ω) ∂π.P + w * π.meanExpiry) ≤
        optCost μ m h p w + ENNReal.ofReal ε := by
  have hz0 : 0 ≤ nvTarget μ h p := hz.le
  obtain ⟨hmenu1, hmenu2⟩ := clearing_cycles_menu μ hμ hint m hm h p w hh hp hw hz
    (Set.Icc 0 (nvTarget μ h p)) measurableSet_Icc ⟨0, le_rfl, hz0⟩ subset_rfl
  -- the optimum over targets in `[0, z]` is the unrestricted optimum
  have hopt : (⨅ (S : DemandEnv μ) (π : Policy S)
      (_ : ∀ t ω, π.y t ω ∈ Set.Icc 0 (nvTarget μ h p)), avgCost S m h p w π.y) =
      optCost μ m h p w := by
    apply le_antisymm
    · unfold optCost
      refine le_iInf (fun S => le_iInf (fun π => ?_))
      obtain ⟨π', hst, hle⟩ := (newsvendor_cap μ hμ hint m hm h p w hh hp hw S).1 π
      refine iInf_le_of_le S (iInf_le_of_le (l1t_clampPol π')
        (iInf_le_of_le (l1t_clampPol_mem π' m hm _ hz0 hst) ?_))
      rw [l1t_clampPol_avg]
      exact hle
    · unfold optCost
      exact le_iInf (fun S => le_iInf (fun π => le_iInf (fun _ =>
        iInf_le_of_le S (iInf_le _ π))))
  -- the cycle infimum over targets in `[0, z]` is the one over stocks at most `z`
  have hcyc : (⨅ (S : DemandEnv μ) (π : Policy S)
      (_ : ∀ t ω, π.y t ω ∈ Set.Icc 0 (nvTarget μ h p)),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P) =
      ⨅ (S : DemandEnv μ) (π : Policy S)
        (_ : ∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t ≤ nvTarget μ h p),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P := by
    apply le_antisymm
    · refine le_iInf (fun S => le_iInf (fun π => le_iInf (fun hst => ?_)))
      refine iInf_le_of_le S (iInf_le_of_le (l1t_clampPol π)
        (iInf_le_of_le (l1t_clampPol_mem π m hm _ hz0 hst) ?_))
      simp only [l1t_clampPol_cost, le_refl]
    · refine le_iInf (fun S => le_iInf (fun π => le_iInf (fun hy => ?_)))
      refine iInf_le_of_le S (iInf_le_of_le π (iInf_le_of_le ?_ le_rfl))
      intro t ω
      exact (l1_stock_bounds m hm _ (fun k => π.y k ω) _ hz0 (fun t => (hy t ω).2) t).2
  refine ⟨?_, fun ε hε => ?_⟩
  · rw [← hopt, hmenu1, hcyc]
  · obtain ⟨π, hπ, h1, h2⟩ := hmenu2 ε hε
    refine ⟨π, fun t ω => (hπ t ω).2, ?_, ?_⟩
    · rw [← hopt]; exact h1
    · rw [← hopt]; exact h2
