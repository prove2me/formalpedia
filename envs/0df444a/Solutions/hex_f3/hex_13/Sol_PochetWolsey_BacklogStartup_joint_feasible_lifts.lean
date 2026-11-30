-- Prove2me | solution 1 for PochetWolsey.BacklogStartup.joint_feasible_lifts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:53.460981+00:00
-- url     : https://prove2.me/submissions/007a7777-0ebc-4e2c-9173-06de1933fea4

import Mathlib
import Definitions.hex_82.hex_4d.Def_PochetWolsey_BacklogStartup_JointModel

namespace PochetWolsey.BacklogStartup

noncomputable def lift_E {n : ℕ} (p : JointPoint n) (u : ℕ) : ℝ :=
  stock p.s u - stock p.r u

noncomputable def lift_A {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : ℝ :=
  if period p.y u = 1 then 0
  else if 0 < period d u then min 1 (max 0 (lift_E p (u - 1) / period d u)) else 0

noncomputable def lift_B {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : ℝ :=
  if period p.y u = 1 then 0
  else if 0 < period d u then min 1 (max 0 (-lift_E p u / period d u))
  else if lift_E p u < 0 then 1 else 0

lemma lift_sum_bot (f : ℕ → ℝ) (m t : ℕ) (h : m ≤ t) :
    ∑ u ∈ Finset.Icc m t, f u = f m + ∑ u ∈ Finset.Icc (m+1) t, f u := by
  rw [Finset.Icc_eq_cons_Ioc h, Finset.sum_cons, Finset.Icc_add_one_left_eq_Ioc]

lemma lift_period_fin {n : ℕ} (f : ℕ → ℝ) (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ n) :
    period (fun i : Fin n => f (i.val + 1)) u = f u := by
  unfold period
  rw [dif_pos ⟨h1, h2⟩]
  show f (u - 1 + 1) = f u
  congr 1
  omega

lemma lift_period_bin {n : ℕ} {v : Fin n → ℝ} (hv : Binary v) (u : ℕ) :
    period v u = 0 ∨ period v u = 1 := by
  unfold period
  split_ifs
  · exact hv _
  · exact Or.inl rfl

lemma lift_period_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (u : ℕ) :
    0 ≤ period v u := by
  unfold period
  split_ifs
  · exact hv _
  · exact le_refl _

lemma lift_stock_nonneg {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 ≤ v i) (u : ℕ) :
    0 ≤ stock v u := by
  unfold stock
  split_ifs
  · exact hv _
  · exact le_refl _

lemma lift_clamp (e D : ℝ) (hD : 0 ≤ D) : min D (max 0 e) + max (e - D) 0 = max e 0 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma lift_A_nonneg {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : 0 ≤ lift_A d p u := by
  unfold lift_A
  split_ifs
  · exact le_refl _
  · exact le_min zero_le_one (le_max_left _ _)
  · exact le_refl _

lemma lift_A_le_one {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : lift_A d p u ≤ 1 := by
  unfold lift_A
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _
  · exact zero_le_one

lemma lift_B_nonneg {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : 0 ≤ lift_B d p u := by
  unfold lift_B
  split_ifs
  · exact le_refl _
  · exact le_min zero_le_one (le_max_left _ _)
  · exact zero_le_one
  · exact le_refl _

lemma lift_B_le_one {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) : lift_B d p u ≤ 1 := by
  unfold lift_B
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _
  · exact le_refl _
  · exact zero_le_one

lemma lift_A_y1 {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (h : period p.y u = 1) :
    lift_A d p u = 0 := by
  unfold lift_A; rw [if_pos h]

lemma lift_B_y1 {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (h : period p.y u = 1) :
    lift_B d p u = 0 := by
  unfold lift_B; rw [if_pos h]

lemma lift_dA {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (h : period p.y u ≠ 1)
    (hD : 0 ≤ period d u) :
    period d u * lift_A d p u = min (period d u) (max 0 (lift_E p (u - 1))) := by
  unfold lift_A
  rw [if_neg h]
  split_ifs with hp
  · rw [mul_min_of_nonneg _ _ hD, mul_max_of_nonneg _ _ hD, mul_one, mul_zero,
      mul_div_cancel₀ _ hp.ne']
  · have : period d u = 0 := le_antisymm (not_lt.mp hp) hD
    rw [this]; simp

lemma lift_dB {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (h : period p.y u ≠ 1)
    (hD : 0 ≤ period d u) :
    period d u * lift_B d p u = min (period d u) (max 0 (-lift_E p u)) := by
  unfold lift_B
  rw [if_neg h]
  split_ifs with hp
  · rw [mul_min_of_nonneg _ _ hD, mul_max_of_nonneg _ _ hD, mul_one, mul_zero,
      mul_div_cancel₀ _ hp.ne']
  · have : period d u = 0 := le_antisymm (not_lt.mp hp) hD
    rw [this]; simp
  · have : period d u = 0 := le_antisymm (not_lt.mp hp) hD
    rw [this]; simp

lemma lift_B_pos {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (hD : 0 ≤ period d u)
    (h : 0 < lift_B d p u) : lift_E p u < 0 := by
  unfold lift_B at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (lt_irrefl _)
  · by_contra hc
    have : -lift_E p u / period d u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD
    have : max 0 (-lift_E p u / period d u) = 0 := max_eq_left this
    rw [this, min_eq_right zero_le_one] at h
    exact lt_irrefl _ h
  · exact h3
  · exact absurd h (lt_irrefl _)

lemma lift_B_one {n : ℕ} (d : Fin n → ℝ) (p : JointPoint n) (u : ℕ) (hy : period p.y u ≠ 1)
    (hneg : lift_E p u < 0) (hle : period d u ≤ -lift_E p u) : lift_B d p u = 1 := by
  unfold lift_B
  rw [if_neg hy]
  split_ifs with h2
  · have : 1 ≤ -lift_E p u / period d u := by rw [le_div_iff₀ h2]; linarith
    rw [max_eq_right (le_trans zero_le_one this), min_eq_left this]
  · rfl

lemma lift_partition (x : ℝ) : min 1 (max 0 x) + min 1 (max 0 (1 - x)) = 1 := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

section feas
variable {n : ℕ} {y0 : ℝ} {d : Fin n → ℝ} {M : ℝ} {p : JointPoint n}

lemma lift_switch (hp : p ∈ JointFeasible y0 d M) (m : ℕ) (h1 : 1 ≤ m) (h2 : m + 1 ≤ n) :
    period p.z (m + 1) - switchOff p.w m = period p.y (m + 1) - period p.y m := by
  have := (hp.1.2.2.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, h2⟩)).1
  simp only [Nat.add_sub_cancel] at this
  rw [this]
  unfold setupState
  rw [if_neg (by omega)]

lemma lift_bal (hp : p ∈ JointFeasible y0 d M) (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ n)
    (hy : period p.y u ≠ 1) : lift_E p u = lift_E p (u - 1) - period d u := by
  have hy0 : period p.y u = 0 := by
    rcases lift_period_bin hp.2.1 u with h | h
    · exact h
    · exact absurd h hy
  obtain ⟨hb, hc⟩ := hp.2.2.2.2 u (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hx : 0 ≤ period p.x u := lift_period_nonneg hp.1.1 u
  rw [hy0, mul_zero] at hc
  unfold lift_E
  linarith

lemma lift_y_off (hp : p ∈ JointFeasible y0 d M) (m : ℕ) (h1 : 1 ≤ m) (h2 : m + 1 ≤ n)
    (hz : period p.z (m + 1) = 0) (hym : period p.y m = 0) : period p.y (m + 1) = 0 := by
  have hs := lift_switch hp m h1 h2
  rcases lift_period_bin hp.2.1 (m + 1) with h | h
  · exact h
  · rcases lift_period_bin hp.2.2.2.1 (m + 1) with h' | h' <;>
    · unfold switchOff at hs; rw [hz, h, hym] at hs; rw [h'] at hs; norm_num at hs

lemma lift_y_on (hp : p ∈ JointFeasible y0 d M) (m : ℕ) (h1 : 1 ≤ m) (h2 : m + 1 ≤ n)
    (hw : switchOff p.w m = 0) (hy : period p.y (m + 1) = 0) : period p.y m = 0 := by
  have hs := lift_switch hp m h1 h2
  rw [hw, hy] at hs
  rcases lift_period_bin hp.2.2.1 (m + 1) with h | h <;>
  rcases lift_period_bin hp.2.1 m with h' | h' <;> rw [h, h'] at hs <;> norm_num at hs
  exact h'

lemma lift_part (hp : p ∈ JointFeasible y0 d M) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ n)
    (hD : 0 < period d t) : lift_A d p t + period p.y t + lift_B d p t = 1 := by
  by_cases hy : period p.y t = 1
  · rw [lift_A_y1 d p t hy, lift_B_y1 d p t hy, hy]; norm_num
  · have hy0 : period p.y t = 0 := (lift_period_bin hp.2.1 t).resolve_right hy
    have hE := lift_bal hp t h1 h2 hy
    unfold lift_A lift_B
    rw [if_neg hy, if_pos hD, if_neg hy, if_pos hD]
    have : -lift_E p t / period d t = 1 - lift_E p (t - 1) / period d t := by
      rw [hE]; field_simp; ring
    rw [this, hy0]
    linarith [lift_partition (lift_E p (t - 1) / period d t)]

lemma lift_adj (hp : p ∈ JointFeasible y0 d M) (hd : ∀ t, 0 ≤ d t) (t : ℕ) (h1 : 1 ≤ t)
    (h2 : t + 1 ≤ n) : lift_B d p t ≤ lift_B d p (t + 1) + period p.z (t + 1) := by
  rcases lift_period_bin hp.2.2.1 (t + 1) with hz | hz
  · rw [hz]
    by_cases hy : period p.y t = 1
    · rw [lift_B_y1 d p t hy]; linarith [lift_B_nonneg d p (t + 1)]
    · have hy0 : period p.y t = 0 := (lift_period_bin hp.2.1 t).resolve_right hy
      have hy1 := lift_y_off hp t h1 h2 hz hy0
      rcases (lift_B_nonneg d p t).eq_or_lt with h | h
      · rw [← h]; linarith [lift_B_nonneg d p (t + 1)]
      · have hneg := lift_B_pos d p t (lift_period_nonneg hd t) h
        have hyne : period p.y (t + 1) ≠ 1 := by rw [hy1]; norm_num
        have hbal := lift_bal hp (t + 1) (by omega) h2 hyne
        simp only [Nat.add_sub_cancel] at hbal
        have hD := lift_period_nonneg hd (t + 1)
        rw [lift_B_one d p (t + 1) hyne (by linarith) (by linarith)]
        linarith [lift_B_le_one d p t]
  · rw [hz]; linarith [lift_B_le_one d p t, lift_B_nonneg d p (t + 1)]

lemma lift_sw_nonneg (hp : p ∈ JointFeasible y0 d M) (j : ℕ) : 0 ≤ switchOff p.w j := by
  rcases lift_period_bin hp.2.2.2.1 (j + 1) with h | h <;> unfold switchOff <;> rw [h] <;> norm_num

lemma lift_z_nonneg (hp : p ∈ JointFeasible y0 d M) (j : ℕ) : 0 ≤ period p.z j := by
  rcases lift_period_bin hp.2.2.1 j with h | h <;> rw [h] <;> norm_num

lemma lift_stock_aux (hp : p ∈ JointFeasible y0 d M) (hd : ∀ t, 0 ≤ d t) (t : ℕ) (ht : 1 ≤ t) :
    ∀ m, t - 1 ≤ m → m ≤ n →
      (∑ u ∈ Finset.Icc t m, period d u *
          (lift_A d p u - ∑ j ∈ Finset.Icc t (u - 1), switchOff p.w j)) ≤ max (lift_E p (t - 1)) 0 ∧
      ((∀ j ∈ Finset.Icc t (m - 1), switchOff p.w j = 0) → (m = t - 1 ∨ period p.y m = 0) →
        (∑ u ∈ Finset.Icc t m, period d u *
          (lift_A d p u - ∑ j ∈ Finset.Icc t (u - 1), switchOff p.w j)) + max (lift_E p m) 0 ≤
          max (lift_E p (t - 1)) 0) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    have he : Finset.Icc t (t - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [he, Finset.sum_empty]
    exact ⟨by simp, fun _ _ => by simp⟩
  | succ m hm ih =>
    intro hmn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel]
    have hD := lift_period_nonneg hd (m + 1)
    have part2 : (∀ j ∈ Finset.Icc t m, switchOff p.w j = 0) → period p.y (m + 1) = 0 →
        (∑ u ∈ Finset.Icc t m, period d u *
          (lift_A d p u - ∑ j ∈ Finset.Icc t (u - 1), switchOff p.w j)) +
          period d (m + 1) * (lift_A d p (m + 1) - ∑ j ∈ Finset.Icc t m, switchOff p.w j) +
          max (lift_E p (m + 1)) 0 ≤ max (lift_E p (t - 1)) 0 := by
      intro hw hy
      have hsum : ∑ j ∈ Finset.Icc t m, switchOff p.w j = 0 := Finset.sum_eq_zero hw
      have hyne : period p.y (m + 1) ≠ 1 := by rw [hy]; norm_num
      rw [hsum, sub_zero, lift_dA d p (m + 1) hyne hD, lift_bal hp (m + 1) (by omega) hmn hyne]
      simp only [Nat.add_sub_cancel]
      have hflag : m = t - 1 ∨ period p.y m = 0 := by
        by_cases hmt : m = t - 1
        · exact Or.inl hmt
        · exact Or.inr (lift_y_on hp m (by omega) hmn
            (hw m (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)) hy)
      have := ih2 (fun j hj => hw j (by simp only [Finset.mem_Icc] at hj ⊢; omega)) hflag
      have hc := lift_clamp (lift_E p m) (period d (m + 1)) hD
      linarith
    constructor
    · by_cases hw : ∀ j ∈ Finset.Icc t m, switchOff p.w j = 0
      · rcases lift_period_bin hp.2.1 (m + 1) with hy | hy
        · have := part2 hw hy
          have := le_max_right (lift_E p (m + 1)) 0
          linarith
        · rw [lift_A_y1 d p _ hy, Finset.sum_eq_zero hw]
          simpa using ih1
      · push Not at hw
        obtain ⟨j, hj, hj0⟩ := hw
        have hj1 : switchOff p.w j = 1 := (lift_period_bin hp.2.2.2.1 (j + 1)).resolve_left hj0
        have h1 : 1 ≤ ∑ j ∈ Finset.Icc t m, switchOff p.w j :=
          hj1 ▸ Finset.single_le_sum (fun i _ => lift_sw_nonneg hp i) hj
        have hA := lift_A_le_one d p (m + 1)
        have : period d (m + 1) * (lift_A d p (m + 1) - ∑ j ∈ Finset.Icc t m, switchOff p.w j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hD (by linarith)
        linarith
    · intro hw hy
      rcases hy with hy | hy
      · omega
      · exact part2 hw hy

lemma lift_stock (hp : p ∈ JointFeasible y0 d M) (hd : ∀ t, 0 ≤ d t) (t k : ℕ) (ht : 1 ≤ t)
    (htk : t ≤ k) (hk : k ≤ n) :
    (∑ u ∈ Finset.Icc t k, period d u *
          (lift_A d p u - ∑ j ∈ Finset.Icc t (u - 1), switchOff p.w j)) ≤ stock p.s (t - 1) := by
  refine le_trans (lift_stock_aux hp hd t ht k (by omega) hk).1 (max_le ?_ ?_)
  · unfold lift_E; linarith [lift_stock_nonneg hp.1.2.2.1 (t - 1)]
  · exact lift_stock_nonneg hp.1.2.1 (t - 1)

lemma lift_back_aux (hp : p ∈ JointFeasible y0 d M) (hd : ∀ t, 0 ≤ d t) (t : ℕ) (htn : t ≤ n) :
    ∀ i m, m + i = t + 1 → 1 ≤ m →
      (∑ u ∈ Finset.Icc m t, period d u *
          (lift_B d p u - ∑ j ∈ Finset.Icc (u + 1) t, period p.z j)) ≤ max (-lift_E p t) 0 ∧
      ((∀ j ∈ Finset.Icc (m + 1) t, period p.z j = 0) → (m = t + 1 ∨ period p.y m = 0) →
        (∑ u ∈ Finset.Icc m t, period d u *
          (lift_B d p u - ∑ j ∈ Finset.Icc (u + 1) t, period p.z j)) + max (-lift_E p (m - 1)) 0 ≤
          max (-lift_E p t) 0) := by
  intro i
  induction i with
  | zero =>
    intro m hm _
    have hm' : m = t + 1 := by omega
    subst hm'
    have he : Finset.Icc (t + 1) t = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [he, Finset.sum_empty]
    exact ⟨by simp, fun _ _ => by simp⟩
  | succ i ih =>
    intro m hm h1
    obtain ⟨ih1, ih2⟩ := ih (m + 1) (by omega) (by omega)
    have hmt : m ≤ t := by omega
    rw [lift_sum_bot _ m t hmt]
    have hD := lift_period_nonneg hd m
    have part2 : (∀ j ∈ Finset.Icc (m + 1) t, period p.z j = 0) → period p.y m = 0 →
        period d m * (lift_B d p m - ∑ j ∈ Finset.Icc (m + 1) t, period p.z j) +
          (∑ u ∈ Finset.Icc (m + 1) t, period d u *
            (lift_B d p u - ∑ j ∈ Finset.Icc (u + 1) t, period p.z j)) +
          max (-lift_E p (m - 1)) 0 ≤ max (-lift_E p t) 0 := by
      intro hz hy
      have hsum : ∑ j ∈ Finset.Icc (m + 1) t, period p.z j = 0 := Finset.sum_eq_zero hz
      have hyne : period p.y m ≠ 1 := by rw [hy]; norm_num
      have hbal := lift_bal hp m h1 (by omega) hyne
      rw [hsum, sub_zero, lift_dB d p m hyne hD]
      have hflag : m + 1 = t + 1 ∨ period p.y (m + 1) = 0 := by
        by_cases hmt' : m + 1 = t + 1
        · exact Or.inl hmt'
        · exact Or.inr (lift_y_off hp m h1 (by omega)
            (hz (m + 1) (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)) hy)
      have := ih2 (fun j hj => hz j (by simp only [Finset.mem_Icc] at hj ⊢; omega)) hflag
      simp only [Nat.add_sub_cancel] at this
      have hc := lift_clamp (-lift_E p m) (period d m) hD
      have he : -lift_E p (m - 1) = -lift_E p m - period d m := by linarith
      rw [he]
      linarith
    constructor
    · by_cases hz : ∀ j ∈ Finset.Icc (m + 1) t, period p.z j = 0
      · rcases lift_period_bin hp.2.1 m with hy | hy
        · have := part2 hz hy
          have := le_max_right (-lift_E p (m - 1)) 0
          linarith
        · rw [lift_B_y1 d p _ hy, Finset.sum_eq_zero hz]
          simpa using ih1
      · push Not at hz
        obtain ⟨j, hj, hj0⟩ := hz
        have hj1 : period p.z j = 1 := (lift_period_bin hp.2.2.1 j).resolve_left hj0
        have h1 : 1 ≤ ∑ j ∈ Finset.Icc (m + 1) t, period p.z j :=
          hj1 ▸ Finset.single_le_sum (fun i _ => lift_z_nonneg hp i) hj
        have hB := lift_B_le_one d p m
        have : period d m * (lift_B d p m - ∑ j ∈ Finset.Icc (m + 1) t, period p.z j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hD (by linarith)
        linarith
    · intro hz hy
      rcases hy with hy | hy
      · omega
      · exact part2 hz hy

lemma lift_back (hp : p ∈ JointFeasible y0 d M) (hd : ∀ t, 0 ≤ d t) (k t : ℕ) (hk : 1 ≤ k)
    (hkt : k ≤ t) (ht : t ≤ n) :
    (∑ u ∈ Finset.Icc k t, period d u *
          (lift_B d p u - ∑ j ∈ Finset.Icc (u + 1) t, period p.z j)) ≤ stock p.r t := by
  refine le_trans (lift_back_aux hp hd t ht (t + 1 - k) k (by omega) hk).1 (max_le ?_ ?_)
  · unfold lift_E; linarith [lift_stock_nonneg hp.1.2.1 t]
  · exact lift_stock_nonneg hp.1.2.2.1 t

end feas

end PochetWolsey.BacklogStartup

open PochetWolsey.BacklogStartup

theorem solution {n : ℕ} (y0 : ℝ) (hy0 : y0 = 0 ∨ y0 = 1) (d : Fin n → ℝ)
    (hd : ∀ t, 0 ≤ d t) (M : ℝ) (p : JointPoint n) (hp : p ∈ JointFeasible y0 d M) :
    p ∈ JointProjection y0 d := by
  rw [JointProjection, Set.mem_setOf_eq]
  refine ⟨fun i => lift_A d p (i.val + 1), fun i => lift_B d p (i.val + 1), ?_⟩
  rw [JointExtended, Set.mem_setOf_eq]
  refine ⟨hp.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rcases hp.2.1 i with h | h <;> rw [h] <;> norm_num
  · intro i; rcases hp.2.2.1 i with h | h <;> rw [h] <;> norm_num
  · intro i; rcases hp.2.2.2.1 i with h | h <;> rw [h] <;> norm_num
  · intro i; exact lift_A_nonneg d p _
  · intro i; exact lift_B_nonneg d p _
  · intro t ht hD
    rw [Finset.mem_Icc] at ht
    dsimp only
    rw [lift_period_fin (lift_A d p) t ht.1 ht.2, lift_period_fin (lift_B d p) t ht.1 ht.2]
    exact lift_part hp t ht.1 ht.2 hD
  · intro t ht
    rw [Finset.mem_Icc] at ht
    dsimp only
    rw [lift_period_fin (lift_B d p) t (by omega) (by omega),
      lift_period_fin (lift_B d p) (t + 1) (by omega) (by omega)]
    exact lift_adj hp hd t ht.1 (by omega)
  · intro t ht k hk
    rw [Finset.mem_Icc] at ht hk
    dsimp only
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (lift_stock hp hd t k ht.1 hk.1 hk.2)
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [lift_period_fin (lift_A d p) u (by omega) (by omega)]
  · intro k hk t ht
    rw [Finset.mem_Icc] at ht hk
    dsimp only
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (lift_back hp hd k t hk.1 ht.1 ht.2)
    intro u hu
    rw [Finset.mem_Icc] at hu
    rw [lift_period_fin (lift_B d p) u (by omega) (by omega)]
