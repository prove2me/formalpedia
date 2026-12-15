-- Prove2me | solution 1 for Davidiuk2026Chores.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:26:57.33646+00:00
-- url     : https://prove2.me/submissions/e69e2fc2-f9c8-4887-8c35-cc1c95ca3b1f

import Mathlib
import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs

set_option autoImplicit false

namespace Davidiuk2026Chores

open Finset

/-! Water-filling lemmas (3) and Lemma 4.1 (our earlier accepted proofs, inlined). -/

theorem wfStep_spec {n : ℕ} (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ) (h : (univ : Finset (Fin n)).Nonempty) :
    ∃ k, (∀ j, (a k : ℝ) + ρ * b k ≤ a j + ρ * b j) ∧
      wfStep ρ b a = Function.update a k (a k + 1) := by
  unfold wfStep
  rw [dif_pos h]
  refine ⟨_, fun j => ?_, rfl⟩
  have hmem := max'_mem (univ.filter fun i => (a i : ℝ) + ρ * b i =
      univ.inf' h (fun j => (a j : ℝ) + ρ * b j)) (by
        obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
        exact ⟨i, by simp [hi]⟩)
  rw [mem_filter] at hmem
  rw [hmem.2]
  exact inf'_le _ (mem_univ j)

theorem wf_eq3 (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (s : ℕ) (i : Fin n) (hi : 0 < wf ρ b s i)
    (j : Fin n) : (wf ρ b s i : ℝ) - 1 + ρ * b i ≤ wf ρ b s j + ρ * b j := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  induction s generalizing i j with
  | zero => simp [wf] at hi
  | succ s ih =>
    obtain ⟨k, hk, hstep⟩ := wfStep_spec ρ b (wf ρ b s) hne
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    have hge : ∀ l, (wf ρ b s l : ℝ) ≤ wf ρ b (s + 1) l := by
      intro l
      rw [hw]
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hl]
    by_cases hik : i = k
    · subst hik
      have e1 := hge j
      have e2 := hk j
      rw [hw] at e1 ⊢
      rw [Function.update_self]
      push_cast
      linarith
    · have hi' : 0 < wf ρ b s i := by
        rw [hw, Function.update_of_ne hik] at hi; exact hi
      have h1 := ih i hi' j
      have h2 := hge j
      rw [hw, Function.update_of_ne hik]
      rw [hw] at h2
      linarith

/-! ### Lemma 4.1: agents holding type `A` satisfy EFX -/

theorem lemma_4_1 (n mA : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (b : Fin n → ℕ) (t : Fin n) (ht : 1 ≤ r t) (hbt : ∀ j, t < j → b j = 0)
    (hp : IsThresholdProper r (wf (r t) b mA) b t) (i : Fin n) (hi : 1 ≤ wf (r t) b mA i)
    (j : Fin n) :
    (cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - 1 ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) ∧
    (1 ≤ b i → cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - r i ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) := by
  have hri0 : 0 < r i := hr i
  set a := wf (r t) b mA with ha
  set ρ := r t with hρ
  have h3 := wf_eq3 n ρ b mA i hi j
  rw [← ha] at h3
  have hai : (1 : ℝ) ≤ a i := by exact_mod_cast hi
  have hbj : (0 : ℝ) ≤ b j := by positivity
  have haj : (0 : ℝ) ≤ a j := by positivity
  simp only [cost, one_mul]
  rcases lt_trichotomy i t with hit | hit | hit
  · have hri : r i ≤ ρ := hmono hit.le
    have hpi := hp.1 i hit
    have g1 : (a i : ℝ) + r i * b i - 1 ≤ a j + r i * b j := by
      rcases le_or_gt (b j) (b i) with hb | hb
      · have hb' : (b j : ℝ) ≤ b i := by exact_mod_cast hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hri) (sub_nonneg.mpr hb')]
      · have hb' : (b i : ℝ) + 1 ≤ b j := by
          have : b i + 1 ≤ b j := hb
          exact_mod_cast this
        nlinarith [hri0]
    exact ⟨g1, fun _ => by linarith⟩
  · subst hit
    exact ⟨by linarith, fun _ => by linarith⟩
  · have hri : ρ ≤ r i := hmono hit.le
    have hbi : b i = 0 := hbt i hit
    refine ⟨?_, fun h => by rw [hbi] at h; exact absurd h (by norm_num)⟩
    rw [hbi]
    rw [hbi] at h3
    push_cast at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hri hbj]

/-! ### New shared lemmas -/

theorem wfStep_strict {n : ℕ} (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ)
    (h : (univ : Finset (Fin n)).Nonempty) :
    ∃ k, (∀ j, (a k : ℝ) + ρ * b k ≤ a j + ρ * b j) ∧
      (∀ j, k < j → (a k : ℝ) + ρ * b k < a j + ρ * b j) ∧
      wfStep ρ b a = Function.update a k (a k + 1) := by
  unfold wfStep
  rw [dif_pos h]
  have hne : (univ.filter fun i => (a i : ℝ) + ρ * b i =
      univ.inf' h (fun j => (a j : ℝ) + ρ * b j)).Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
    exact ⟨i, by simp [hi]⟩
  have hmem := max'_mem _ hne
  rw [mem_filter] at hmem
  refine ⟨_, fun j => ?_, fun j hj => ?_, rfl⟩
  · rw [hmem.2]
    exact inf'_le _ (mem_univ j)
  · rw [hmem.2]
    refine lt_of_le_of_ne (inf'_le _ (mem_univ j)) fun he => ?_
    exact absurd (le_max' _ j (mem_filter.mpr ⟨mem_univ j, he.symm⟩)) (not_le.mpr hj)

theorem wf_sum (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (h : (univ : Finset (Fin n)).Nonempty) (s : ℕ) :
    ∑ i, wf ρ b s i = s := by
  induction s with
  | zero => simp [wf]
  | succ s ih =>
    obtain ⟨k, _, hstep⟩ := wfStep_spec ρ b (wf ρ b s) h
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    rw [hw, sum_update_of_mem (mem_univ k)]
    rw [← add_sum_erase _ _ (mem_univ k), ← sdiff_singleton_eq_erase] at ih
    omega

theorem wf_strict (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (s : ℕ) (i : Fin n) (hi : 0 < wf ρ b s i)
    (j : Fin n) (hij : i < j) :
    (wf ρ b s i : ℝ) - 1 + ρ * b i < wf ρ b s j + ρ * b j := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  induction s with
  | zero => simp [wf] at hi
  | succ s ih =>
    obtain ⟨k, _, hk, hstep⟩ := wfStep_strict ρ b (wf ρ b s) hne
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    have hge : (wf ρ b s j : ℝ) ≤ wf ρ b (s + 1) j := by
      rw [hw]
      by_cases hl : j = k
      · subst hl; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hl]
    by_cases hik : i = k
    · subst hik
      have e2 := hk j hij
      have e3 : (wf ρ b (s + 1) i : ℝ) = wf ρ b s i + 1 := by
        rw [hw, Function.update_self]; push_cast; rfl
      linarith
    · have e3 : wf ρ b (s + 1) i = wf ρ b s i := by rw [hw, Function.update_of_ne hik]
      rw [e3] at hi ⊢
      linarith [ih hi]

theorem bvec_gt {n : ℕ} (mB : ℕ) (t : Fin n) (k : ℕ) (j : Fin n) (h : t < j) :
    bvec mB t k j = 0 := by
  unfold bvec
  rw [if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]

theorem bvec_self {n : ℕ} (mB : ℕ) (t : Fin n) (k : ℕ) : bvec mB t k t = k := by
  simp [bvec]

/-- At the last stage for pivot `t` the agents up to `t` share `mB` evenly. -/
theorem bvec_end {n : ℕ} (mB : ℕ) (t i : Fin n) (h : i ≤ t) :
    bvec mB t (mB / (t.val + 1)) i =
      mB / (t.val + 1) + if i.val < mB % (t.val + 1) then 1 else 0 := by
  have hdm := Nat.div_add_mod mB (t.val + 1)
  have hml : mB % (t.val + 1) < t.val + 1 := Nat.mod_lt mB (Nat.succ_pos t.val)
  rcases h.lt_or_eq with hlt | heq
  · unfold bvec
    rw [if_pos hlt]
    have hv : i.val < t.val := hlt
    generalize mB / (t.val + 1) = q at *
    generalize mB % (t.val + 1) = s at *
    have e : mB - q = t.val * q + s := by
      have : (t.val + 1) * q = t.val * q + q := by ring
      omega
    rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
    rcases (Nat.lt_succ_iff.mp hml).lt_or_eq with hs | hs
    · rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]; rfl
    · subst hs
      rw [Nat.div_self (by omega), Nat.mod_self]
      simp [hv]
  · subst heq
    rw [bvec_self, if_neg (by omega)]
    rfl

/-- Only agents holding no `A` chore need checking. -/
theorem efx_reduce (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (k : ℕ) (hX : WProper r mA mB t k)
    (H : ∀ i j, i ≤ t → avec r mA mB t k i = 0 → 1 ≤ bvec mB t k i →
      r i * bvec mB t k i - r i ≤ avec r mA mB t k j + r i * bvec mB t k j) :
    IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  have hp : IsThresholdProper r (wf (r t) (bvec mB t k) mA) (bvec mB t k) t :=
    ⟨hX, fun j hj => by rw [bvec_gt mB t k j hj]; simp⟩
  intro i j
  rcases Nat.eq_zero_or_pos (avec r mA mB t k i) with h0 | h0
  · refine ⟨fun h => by omega, fun h => ?_⟩
    have hit : i ≤ t := by
      by_contra hc
      rw [bvec_gt mB t k i (not_le.mp hc)] at h
      omega
    have := H i j hit h0 h
    simp only [cost, h0, Nat.cast_zero, one_mul, zero_add]
    exact this
  · have := lemma_4_1 n mA r hr hmono (bvec mB t k) t hρ (fun j hj => bvec_gt mB t k j hj) hp i h0 j
    exact ⟨fun _ => this.1, this.2⟩

/-- Moving one `B` chore from the earlier agents to the pivot: a donor `δ` loses it. -/
theorem bvec_donor {n : ℕ} (mB : ℕ) (t : Fin n) (ht : 1 ≤ t.val) (k : ℕ)
    (hk : k < mB / (t.val + 1)) :
    ∃ (δ : Fin n) (e : ℕ), δ < t ∧ k ≤ e ∧
      (∀ i, i < t → bvec mB t k i = e + if i ≤ δ then 1 else 0) ∧
      (∀ i, i < t → bvec mB t (k + 1) i = e + if i < δ then 1 else 0) := by
  have hm : (k + 1) * (t.val + 1) ≤ mB := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hk
  have hm' : t.val * (k + 1) + (k + 1) ≤ mB := by
    calc t.val * (k + 1) + (k + 1) = (k + 1) * (t.val + 1) := by ring
      _ ≤ mB := hm
  have hdm := Nat.div_add_mod (mB - k) t.val
  have hml : (mB - k) % t.val < t.val := Nat.mod_lt _ ht
  have hq : k + 1 ≤ (mB - k) / t.val := by
    rw [Nat.le_div_iff_mul_le ht, mul_comm]
    omega
  have hsub : mB - (k + 1) = (mB - k) - 1 := by omega
  have htn := t.isLt
  generalize hqq : (mB - k) / t.val = q at *
  generalize hss : (mB - k) % t.val = s at *
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    obtain ⟨e, rfl⟩ : ∃ e, q = e + 1 := ⟨q - 1, by omega⟩
    have e1 : mB - (k + 1) = t.val * e + (t.val - 1) := by
      have : t.val * (e + 1) = t.val * e + t.val := by ring
      omega
    refine ⟨⟨t.val - 1, by omega⟩, e, Fin.lt_def.mpr (by simp only; omega), by omega,
      fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i.val < t.val := hi
      unfold bvec
      rw [if_pos hi, hqq, hss, if_neg (by omega),
        if_pos (Fin.le_def.mpr (by simp only; omega))]
    · have hi' : i.val < t.val := hi
      unfold bvec
      rw [if_pos hi, e1, Nat.mul_add_div ht, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      rfl
  · have e1 : mB - (k + 1) = t.val * q + (s - 1) := by omega
    refine ⟨⟨s - 1, by omega⟩, q, Fin.lt_def.mpr (by simp only; omega), by omega,
      fun i hi => ?_, fun i hi => ?_⟩
    · unfold bvec
      rw [if_pos hi, hqq, hss]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [Fin.le_def]
      simp only
      omega
    · unfold bvec
      rw [if_pos hi, e1, Nat.mul_add_div ht, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      rfl

/-- The load bound (9): if agent `p` violates properness after the move, then before the move
every agent has load at least `ρ b⁺_p + κ - ρ + r_p`, where `κ < r_p`. -/
theorem load_bound (n mA : ℕ) (ρ rp : ℝ) (b b' : Fin n → ℕ) (t δ p : Fin n) (e κ : ℕ)
    (hδ : δ < t) (hp : p < t) (hρp : rp ≤ ρ) (hκ1 : (κ : ℝ) < rp)
    (hb : ∀ i, i < t → b i = e + if i ≤ δ then 1 else 0)
    (hb' : ∀ i, i < t → b' i = e + if i < δ then 1 else 0)
    (hbt : b' t = b t + 1) (hbg : ∀ i, t < i → b' i = b i)
    (hv : rp ≤ wf ρ b' mA p) (j : Fin n) :
    ρ * b' p + κ - ρ + rp ≤ wf ρ b mA j + ρ * b j := by
  by_contra hcon
  rw [not_le] at hcon
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨p, mem_univ p⟩
  have s1 := wf_sum n ρ b hne mA
  have s2 := wf_sum n ρ b' hne mA
  have h1 := fun i hi => wf_eq3 n ρ b mA i hi j
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hcp : κ + 1 ≤ wf ρ b' mA p := by
    have : (κ : ℝ) < wf ρ b' mA p := hκ1.trans_le hv
    exact_mod_cast this
  have hcp' : (κ : ℝ) + 1 ≤ wf ρ b' mA p := by exact_mod_cast hcp
  have h2 := wf_eq3 n ρ b' mA p (by omega)
  generalize wf ρ b mA = a at *
  generalize wf ρ b' mA = a' at *
  -- `N i` is `a i`, plus one for the agent `j` of small load
  have hN : ∀ i, a i + (if i = j then 1 else 0) = 0 ∨
      ((a i + (if i = j then 1 else 0) : ℕ) : ℝ) - 1 + ρ * b i < ρ * b' p + κ - ρ + rp := by
    intro i
    by_cases hij : i = j
    · subst hij
      right
      rw [if_pos rfl]
      push_cast
      linarith
    · rw [if_neg hij, Nat.add_zero]
      rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith [h1 i h0])
  -- gains: `X` at the donor and `Y` at `p`, with `X + Y = κ + 1`
  obtain ⟨X, Y, hXY, hG⟩ : ∃ X Y : ℕ, X + Y = κ + 1 ∧ ∀ i,
      a i + (if i = j then 1 else 0) + (if i = δ then X else 0) + (if i = p then Y else 0) ≤
        a' i + (if i = t then κ + 1 else 0) := by
    have hpt : p ≠ t := hp.ne
    have hδt : δ ≠ t := hδ.ne
    -- the pivot, and every agent outside `{t, δ}`
    have hT : a t + (if t = j then 1 else 0) ≤ a' t + (κ + 1) := by
      rcases hN t with h | h
      · omega
      · have h3 := h2 t
        rw [hbt] at h3
        generalize a t + (if t = j then 1 else 0) = N at *
        push_cast at h3
        have : (N : ℝ) < ((a' t + (κ + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hO : ∀ i, i ≠ t → i ≠ δ → a i + (if i = j then 1 else 0) ≤ a' i := by
      intro i hit hid
      have hbe : b' i = b i := by
        rcases lt_or_gt_of_ne hit with h | h
        · rw [hb i h, hb' i h]
          congr 1
          exact if_congr ⟨le_of_lt, fun h' => lt_of_le_of_ne h' hid⟩ rfl rfl
        · exact hbg i h
      rcases hN i with h | h
      · omega
      · have h3 := h2 i
        rw [hbe] at h3
        generalize a i + (if i = j then 1 else 0) = N at *
        have : (N : ℝ) < ((a' i + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hbδ : b δ = e + 1 := by rw [hb δ hδ, if_pos le_rfl]
    have hb'δ : b' δ = e := by rw [hb' δ hδ, if_neg (lt_irrefl _)]; rfl
    have hNδ := hN δ
    have h2δ := h2 δ
    rw [hbδ] at hNδ
    rw [hb'δ] at h2δ
    rcases lt_or_ge p δ with hpd | hpd
    · have hb'p : b' p = e + 1 := by rw [hb' p hp, if_pos hpd]
      rw [hb'p] at hNδ h2δ
      refine ⟨κ + 1, 0, rfl, fun i => ?_⟩
      rw [ite_self, Nat.add_zero]
      by_cases hit : i = t
      · subst hit; rw [if_neg hδt.symm, if_pos rfl]; exact hT
      rw [if_neg hit]
      by_cases hid : i = δ
      · subst hid
        rw [if_pos rfl]
        have g1 : 2 * κ + 1 ≤ a' i := by
          have : ((2 * κ : ℕ) : ℝ) < a' i := by push_cast at h2δ ⊢; linarith
          exact_mod_cast this
        have g2 : a i + (if i = j then 1 else 0) ≤ κ := by
          rcases hNδ with h | h
          · omega
          · generalize a i + (if i = j then 1 else 0) = N at *
            have : (N : ℝ) < ((κ + 1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
            exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
        omega
      · rw [if_neg hid]; exact hO i hit hid
    · have hb'p : b' p = e := by rw [hb' p hp, if_neg (not_lt.mpr hpd)]; rfl
      rw [hb'p] at hNδ h2δ
      have g0 : a δ + (if δ = j then 1 else 0) = 0 := by
        rcases hNδ with h | h
        · exact h
        · generalize a δ + (if δ = j then 1 else 0) = N at *
          have : (N : ℝ) < ((1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
          exact Nat.lt_one_iff.mp (by exact_mod_cast this)
      rcases hpd.eq_or_lt with hpe | hpl
      · refine ⟨κ + 1, 0, rfl, fun i => ?_⟩
        rw [ite_self, Nat.add_zero]
        by_cases hit : i = t
        · subst hit; rw [if_neg hδt.symm, if_pos rfl]; exact hT
        rw [if_neg hit]
        by_cases hid : i = δ
        · subst hid
          rw [if_pos rfl, g0, hpe]
          omega
        · rw [if_neg hid]; exact hO i hit hid
      · refine ⟨κ, 1, rfl, fun i => ?_⟩
        by_cases hit : i = t
        · subst hit; rw [if_neg hδt.symm, if_neg hpt.symm, if_pos rfl]; exact hT
        rw [if_neg hit]
        by_cases hid : i = δ
        · subst hid
          rw [if_pos rfl, if_neg hpl.ne, g0]
          have : (κ : ℝ) ≤ a' i := by linarith
          have : κ ≤ a' i := by exact_mod_cast this
          omega
        · rw [if_neg hid]
          by_cases hip : i = p
          · subst hip
            rw [if_pos rfl]
            have hbp : b i = e := by rw [hb i hp, if_neg (not_le.mpr hpl)]; rfl
            have g2 : a i + (if i = j then 1 else 0) ≤ κ := by
              rcases hN i with h | h
              · omega
              · rw [hbp, hb'p] at h
                generalize a i + (if i = j then 1 else 0) = N at *
                have : (N : ℝ) < ((κ + 1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
                exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
            omega
          · rw [if_neg hip]; exact hO i hit hid
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hG i
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, s1, s2] at hsum
  omega

theorem lemma_4_4_final (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hlast : t.val + 1 = n) :
    IsEFX (fun _ => 1) r (avec r mA mB t (mB / (t.val + 1))) (bvec mB t (mB / (t.val + 1))) := by
  refine efx_reduce n mA mB r hr hmono t hρ _ hX fun i j hi _ _ => ?_
  have hj : j ≤ t := by
    have := j.isLt
    exact Fin.le_def.mpr (by omega)
  have hle : bvec mB t (mB / (t.val + 1)) i ≤ bvec mB t (mB / (t.val + 1)) j + 1 := by
    rw [bvec_end mB t i hi, bvec_end mB t j hj]
    split_ifs <;> omega
  have hle' : (bvec mB t (mB / (t.val + 1)) i : ℝ) ≤ bvec mB t (mB / (t.val + 1)) j + 1 := by
    exact_mod_cast hle
  have ha : (0 : ℝ) ≤ avec r mA mB t (mB / (t.val + 1)) j := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hle' (hr i).le
  linarith

theorem lemma_4_4_efx (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hat : r t ≤ avec r mA mB t (mB / (t.val + 1)) t) :
    IsEFX (fun _ => 1) r (avec r mA mB t (mB / (t.val + 1))) (bvec mB t (mB / (t.val + 1))) := by
  refine efx_reduce n mA mB r hr hmono t hρ _ hX fun i j hi _ _ => ?_
  have hri := (hr i).le
  have ha : (0 : ℝ) ≤ avec r mA mB t (mB / (t.val + 1)) j := Nat.cast_nonneg _
  rcases le_or_gt j t with hj | hj
  · have hle : bvec mB t (mB / (t.val + 1)) i ≤ bvec mB t (mB / (t.val + 1)) j + 1 := by
      rw [bvec_end mB t i hi, bvec_end mB t j hj]
      split_ifs <;> omega
    have hle' : (bvec mB t (mB / (t.val + 1)) i : ℝ) ≤ bvec mB t (mB / (t.val + 1)) j + 1 := by
      exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hle' hri
    linarith
  · have h1 : (1 : ℝ) ≤ avec r mA mB t (mB / (t.val + 1)) t := hρ.trans hat
    have hpos : 0 < avec r mA mB t (mB / (t.val + 1)) t := by
      have : 1 ≤ avec r mA mB t (mB / (t.val + 1)) t := by exact_mod_cast h1
      omega
    have h3 := wf_eq3 n (r t) (bvec mB t (mB / (t.val + 1))) mA t hpos j
    change (avec r mA mB t (mB / (t.val + 1)) t : ℝ) - 1 + _ ≤
      avec r mA mB t (mB / (t.val + 1)) j + _ at h3
    have hle : bvec mB t (mB / (t.val + 1)) i ≤ bvec mB t (mB / (t.val + 1)) t + 1 := by
      rw [bvec_end mB t i hi, bvec_end mB t t le_rfl]
      split_ifs <;> omega
    have hle' : (bvec mB t (mB / (t.val + 1)) i : ℝ) ≤ bvec mB t (mB / (t.val + 1)) t + 1 := by
      exact_mod_cast hle
    rw [bvec_gt mB t _ j hj] at h3 ⊢
    have e1 := mul_le_mul_of_nonneg_left hle' hri
    have e2 := mul_le_mul_of_nonneg_right (hmono hi)
      (Nat.cast_nonneg (α := ℝ) (bvec mB t (mB / (t.val + 1)) t))
    push_cast at h3 ⊢
    linarith

theorem lemma_4_4_pass (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hat : (avec r mA mB t (mB / (t.val + 1)) t : ℝ) < r t) (t' : Fin n)
    (ht' : t'.val = t.val + 1) :
    WProper r mA mB t' 0 := by
  have _ := hr
  have hbb : bvec mB t' 0 = bvec mB t (mB / (t.val + 1)) := by
    funext i
    rcases le_or_gt i t with hi | hi
    · rw [bvec_end mB t i hi]
      have hit : i < t' := by
        have : i.val ≤ t.val := hi
        exact Fin.lt_def.mpr (by omega)
      unfold bvec
      rw [if_pos hit, ht', Nat.sub_zero]
    · rw [bvec_gt mB t _ i hi]
      have hit : t' ≤ i := by
        have : t.val < i.val := hi
        exact Fin.le_def.mpr (by omega)
      rcases hit.lt_or_eq with h | h
      · exact bvec_gt mB t' 0 i h
      · rw [← h, bvec_self]
  have htt : t ≤ t' := Fin.le_def.mpr (by omega)
  have hσ : r t ≤ r t' := hmono htt
  intro p hp
  by_contra hcon
  rw [not_lt] at hcon
  unfold avec at hcon hat
  unfold WProper avec at hX
  rw [hbb] at hcon
  have hpt : p ≤ t := by
    have : p.val < t'.val := hp
    exact Fin.le_def.mpr (by omega)
  have hap : (wf (r t) (bvec mB t (mB / (t.val + 1))) mA p : ℝ) < r p := by
    rcases hpt.lt_or_eq with h | h
    · exact hX p h
    · rw [h]; exact hat
  have hrp : r p ≤ r t := hmono hpt
  generalize bvec mB t (mB / (t.val + 1)) = b at *
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨p, mem_univ p⟩
  have s1 := wf_sum n (r t) b hne mA
  have s2 := wf_sum n (r t') b hne mA
  have hlt : wf (r t) b mA p < wf (r t') b mA p := by exact_mod_cast hap.trans_le hcon
  have hex : ∃ i, wf (r t') b mA i < wf (r t) b mA i := by
    by_contra hno
    push Not at hno
    have := sum_lt_sum (fun i _ => hno i) ⟨p, mem_univ p, hlt⟩
    omega
  obtain ⟨i, hi⟩ := hex
  have e1 := wf_eq3 n (r t) b mA i (by omega) p
  have e2 := wf_eq3 n (r t') b mA p (by omega) i
  have c1 : (wf (r t) b mA p : ℝ) + 1 ≤ wf (r t') b mA p := by exact_mod_cast hlt
  have c2 : (wf (r t') b mA i : ℝ) + 1 ≤ wf (r t) b mA i := by exact_mod_cast hi
  have c3 : (0 : ℝ) ≤ wf (r t') b mA i := Nat.cast_nonneg _
  rcases lt_trichotomy (b i) (b p) with h | h | h
  · have h' : (b i : ℝ) < b p := by exact_mod_cast h
    have hrr : r t' = r t := by
      refine le_antisymm ?_ hσ
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h')]
    rw [hrr] at hlt
    exact lt_irrefl _ hlt
  · rw [h] at e1 e2
    rcases lt_trichotomy i p with hip | hip | hip
    · have := wf_strict n (r t) b mA i (by omega) p hip
      rw [h] at this
      linarith
    · subst hip; omega
    · have := wf_strict n (r t') b mA p (by omega) i hip
      rw [h] at this
      linarith
  · have h' : (b p : ℝ) + 1 ≤ b i := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' (zero_le_one.trans hρ)]

theorem lemma_4_3 (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (ht : 1 ≤ t.val) (hρ : 1 ≤ r t) (k : ℕ) (hk : k < mB / (t.val + 1))
    (hX : WProper r mA mB t k) (hX' : ¬ WProper r mA mB t (k + 1)) :
    IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  obtain ⟨δ, e, hδ, hke, hb, hb'⟩ := bvec_donor mB t ht k hk
  unfold WProper at hX'
  push Not at hX'
  obtain ⟨p, hp, hv⟩ := hX'
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : ℕ, (κ : ℝ) < r p ∧ r p ≤ κ + 1 := by
    have hc : 0 < ⌈r p⌉₊ := Nat.ceil_pos.mpr (hr p)
    refine ⟨⌈r p⌉₊ - 1, Nat.lt_ceil.mp (by omega), (Nat.le_ceil _).trans ?_⟩
    have : ⌈r p⌉₊ ≤ (⌈r p⌉₊ - 1) + 1 := by omega
    exact_mod_cast this
  have h9 := load_bound n mA (r t) (r p) (bvec mB t k) (bvec mB t (k + 1)) t δ p e κ hδ hp
    (hmono hp.le) hκ1 hb hb' (by rw [bvec_self, bvec_self])
    (fun i hi => by rw [bvec_gt mB t _ i hi, bvec_gt mB t _ i hi]) hv
  refine efx_reduce n mA mB r hr hmono t hρ k hX fun i j hi _ _ => ?_
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h9j := h9 j
  change _ ≤ (avec r mA mB t k j : ℝ) + _ at h9j
  have hri := hr i
  have hrp := hr p
  have hrt : r i ≤ r t := hmono hi
  have ha : (0 : ℝ) ≤ avec r mA mB t k j := Nat.cast_nonneg _
  have hbi : bvec mB t k i ≤ e + 1 := by
    rcases hi.lt_or_eq with h | h
    · rw [hb i h]; split_ifs <;> omega
    · rw [h, bvec_self]; omega
  have hbp : e ≤ bvec mB t (k + 1) p := by rw [hb' p hp]; omega
  rcases le_or_gt (bvec mB t k i) (bvec mB t k j + 1) with hc | hc
  · have hc' : (bvec mB t k i : ℝ) ≤ bvec mB t k j + 1 := by exact_mod_cast hc
    have := mul_le_mul_of_nonneg_left hc' hri.le
    linarith
  · have hc' : (bvec mB t k j : ℝ) + 2 ≤ bvec mB t k i := by
      have : bvec mB t k j + 2 ≤ bvec mB t k i := hc
      exact_mod_cast this
    rcases le_or_gt i p with hip | hip
    · have hrip : r i ≤ r p := hmono hip
      have h11 : (bvec mB t k i : ℝ) ≤ bvec mB t (k + 1) p + 1 := by
        have : bvec mB t k i ≤ bvec mB t (k + 1) p + 1 := by omega
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left h11 (hri.le.trans hrt),
        mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hc')]
    · have h11 : (bvec mB t k i : ℝ) ≤ bvec mB t (k + 1) p := by
        have : bvec mB t k i ≤ bvec mB t (k + 1) p := by
          rcases hi.lt_or_eq with h | h
          · rw [hb i h, hb' p hp]
            by_cases hd : i ≤ δ
            · rw [if_pos hd, if_pos (hip.trans_le hd)]
            · rw [if_neg hd]; omega
          · rw [h, bvec_self]; omega
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left h11 (hri.le.trans hrt),
        mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hc')]

theorem sum_cast_eq {n : ℕ} (a : Fin n → ℕ) (m : ℕ) (h : ∑ i, a i = m) :
    ∑ i, (a i : ℝ) = m := by
  rw [← h]; push_cast; rfl

theorem proposition_3_1 (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (a b : Fin n → ℕ) (hc : IsCompleteAlloc mA mB a b) (t : Fin n) (hp : IsThresholdProper r a b t) :
    IsPO mA mB (fun _ => 1) r a b := by
  rintro ⟨a', b', hc', hweak, i0, hstrict⟩
  simp only [cost, one_mul] at hweak hstrict
  set ρ := r t with hρ
  have hρpos : 0 < ρ := hr t
  -- each agent's change, at the common coefficients `(1, ρ)`, is nonpositive
  have key : ∀ i, ((a' i : ℝ) + ρ * b' i) - ((a i : ℝ) + ρ * b i) ≤
      (if r i ≤ ρ then 1 else ρ / r i) *
        (((a' i : ℝ) + r i * b' i) - ((a i : ℝ) + r i * b i)) := by
    intro i
    rcases lt_trichotomy i t with hit | hit | hit
    · have hri : r i ≤ ρ := hmono hit.le
      have hb : (b' i : ℝ) ≤ b i := by
        by_contra hcon
        push Not at hcon
        have h1 : (b i : ℝ) + 1 ≤ b' i := by
          have : b i + 1 ≤ b' i := by exact_mod_cast hcon
          exact_mod_cast this
        have h2 := hweak i
        have h3 := hp.1 i hit
        have h4 : (0 : ℝ) ≤ a' i := by positivity
        nlinarith [hr i]
      rw [if_pos hri, one_mul]
      nlinarith
    · subst hit
      rw [if_pos le_rfl, one_mul]
    · have hri : ρ ≤ r i := hmono hit.le
      have ha : (a' i : ℝ) ≤ a i := by
        by_contra hcon
        push Not at hcon
        have h1 : (a i : ℝ) + 1 ≤ a' i := by
          have : a i + 1 ≤ a' i := by exact_mod_cast hcon
          exact_mod_cast this
        have h2 := hweak i
        have h3 := hp.2 i hit
        have h4 : (0 : ℝ) ≤ r i * b' i := by have := hr i; positivity
        nlinarith
      by_cases hle : r i ≤ ρ
      · have : r i = ρ := le_antisymm hle hri
        rw [if_pos hle, one_mul, this]
      · rw [if_neg hle]
        have hri0 := hr i
        rw [div_mul_eq_mul_div, le_div_iff₀ hri0]
        nlinarith
  have hcoef : ∀ i, 0 < (if r i ≤ ρ then (1 : ℝ) else ρ / r i) := by
    intro i; split_ifs
    · exact one_pos
    · exact div_pos hρpos (hr i)
  have hle : ∀ i ∈ univ, ((a' i : ℝ) + ρ * b' i) - ((a i : ℝ) + ρ * b i) ≤ 0 := by
    intro i _
    refine (key i).trans ?_
    exact mul_nonpos_of_nonneg_of_nonpos (hcoef i).le (by linarith [hweak i])
  have hlt : ((a' i0 : ℝ) + ρ * b' i0) - ((a i0 : ℝ) + ρ * b i0) < 0 :=
    (key i0).trans_lt (mul_neg_of_pos_of_neg (hcoef i0) (by linarith [hstrict]))
  have hsum := Finset.sum_lt_sum hle ⟨i0, mem_univ _, hlt⟩
  simp only [sum_const_zero, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [sum_cast_eq a' mA hc'.1, sum_cast_eq b' mB hc'.2, sum_cast_eq a mA hc.1,
    sum_cast_eq b mB hc.2] at hsum
  linarith

/-! ### Invariances: swapping types, rescaling, relabelling -/

theorem swap_types (n mA mB : ℕ) (α β : Fin n → ℝ) (a b : Fin n → ℕ) :
    (IsEFX β α b a ↔ IsEFX α β a b) ∧ (IsPO mB mA β α b a ↔ IsPO mA mB α β a b) := by
  have hc : ∀ (x y : Fin n → ℕ) i j, cost β α i (x j) (y j) = cost α β i (y j) (x j) := by
    intro x y i j; simp only [cost]; ring
  constructor
  · simp only [IsEFX, hc]
    exact forall_congr' fun i => forall_congr' fun j => and_comm
  · simp only [IsPO, ParetoDominates, IsCompleteAlloc, hc]
    constructor
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, h4⟩; exact h ⟨b', a', ⟨h2, h1⟩, h3, h4⟩
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, h4⟩; exact h ⟨b', a', ⟨h2, h1⟩, h3, h4⟩

theorem scale_invariance (n mA mB : ℕ) (α β c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (a b : Fin n → ℕ) :
    (IsEFX (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsEFX α β a b) ∧
    (IsPO mA mB (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsPO mA mB α β a b) := by
  have hcost : ∀ i x y, cost (fun i => c i * α i) (fun i => c i * β i) i x y =
      c i * cost α β i x y := by
    intro i x y; simp only [cost]; ring
  constructor
  · simp only [IsEFX, hcost]
    refine forall_congr' fun i => forall_congr' fun j => and_congr ?_ ?_
    · refine imp_congr_right fun _ => ?_
      rw [← mul_sub, mul_le_mul_iff_right₀ (hc i)]
    · refine imp_congr_right fun _ => ?_
      rw [← mul_sub, mul_le_mul_iff_right₀ (hc i)]
  · simp only [IsPO, ParetoDominates, hcost, mul_le_mul_iff_right₀ (hc _),
      mul_lt_mul_iff_right₀ (hc _)]

theorem perm_invariance (n mA mB : ℕ) (σ : Equiv.Perm (Fin n)) (α β : Fin n → ℝ)
    (a b : Fin n → ℕ) :
    (IsEFX (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsEFX α β a b) ∧
    (IsPO mA mB (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsPO mA mB α β a b) := by
  constructor
  · simp only [IsEFX, cost, Function.comp]
    constructor
    · intro h i j
      simpa using h (σ.symm i) (σ.symm j)
    · intro h i j; exact h (σ i) (σ j)
  · simp only [IsPO, ParetoDominates, IsCompleteAlloc, cost, Function.comp]
    constructor
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, i, h4⟩
      refine h ⟨a' ∘ σ, b' ∘ σ, ⟨?_, ?_⟩, fun j => h3 (σ j), σ.symm i, by simpa using h4⟩
      · rw [← h1]; exact Equiv.sum_comp σ a'
      · rw [← h2]; exact Equiv.sum_comp σ b'
    · rintro h ⟨a', b', ⟨h1, h2⟩, h3, i, h4⟩
      refine h ⟨a' ∘ σ.symm, b' ∘ σ.symm, ⟨?_, ?_⟩, fun j => by simpa using h3 (σ.symm j),
        σ i, by simpa using h4⟩
      · rw [← h1]; exact Equiv.sum_comp σ.symm a'
      · rw [← h2]; exact Equiv.sum_comp σ.symm b'

/-! ### Trivial cases (Section 2) -/

theorem orientation (n mA mB : ℕ) (hn : 1 ≤ n) (r : Fin n → ℝ) :
    (1 ≤ n - (univ.filter fun i => r i < 1).card ∧
      mA * (univ.filter fun i => r i < 1).card ≤ mB * (n - (univ.filter fun i => r i < 1).card)) ∨
    (1 ≤ n - (univ.filter fun i => 1 < r i).card ∧
      mB * (univ.filter fun i => 1 < r i).card ≤ mA * (n - (univ.filter fun i => 1 < r i).card)) := by
  set L := (univ.filter fun i => r i < 1).card with hL
  set G := (univ.filter fun i => 1 < r i).card with hG
  have hLG : L + G ≤ n := by
    rw [hL, hG, ← card_union_of_disjoint]
    · simpa using card_le_univ ((univ.filter fun i => r i < 1) ∪ (univ.filter fun i => 1 < r i))
    · rw [disjoint_filter]; intro i _ h1 h2; linarith
  by_cases hH : 1 ≤ n - L
  · by_cases h2 : mA * L ≤ mB * (n - L)
    · exact Or.inl ⟨hH, h2⟩
    · right
      push Not at h2
      have hG1 : 1 ≤ n - G := by
        by_contra hcon
        have hL0 : L = 0 := by omega
        rw [hL0, mul_zero] at h2
        exact absurd h2 (Nat.not_lt_zero _)
      refine ⟨hG1, ?_⟩
      have e1 : mB * G ≤ mB * (n - L) := Nat.mul_le_mul_left _ (by omega)
      have e2 : mA * L ≤ mA * (n - G) := Nat.mul_le_mul_left _ (by omega)
      exact e1.trans (h2.le.trans e2)
  · right
    have hL' : L = n := by omega
    have hG0 : G = 0 := by omega
    rw [hG0]
    simp
    omega


/-! ### Assembling Theorem 5.1 -/

theorem lt_one_iff_of_sorted (n : ℕ) (r : Fin n → ℝ) (hmono : Monotone r) (i : Fin n) :
    r i < 1 ↔ i.val < (univ.filter fun i => r i < 1).card := by
  constructor
  · intro h
    have hsub : Iic i ⊆ univ.filter fun i => r i < 1 := fun j hj =>
      mem_filter.mpr ⟨mem_univ j, (hmono (mem_Iic.mp hj)).trans_lt h⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have hsub : (univ.filter fun i => r i < 1) ⊆ Iio i := fun j hj => by
      rw [mem_filter] at hj
      rw [mem_Iio]
      by_contra hji
      exact hc ((hmono (not_lt.mp hji)).trans_lt hj.2)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- Lemma 4.2, reproved with the strict water-filling inequality. -/
theorem start_proper (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hmono : Monotone r) (t0 : Fin n) (ht0 : t0.val = (univ.filter fun i => r i < 1).card)
    (h2 : mA * t0.val ≤ mB * (n - t0.val)) (hpos : 1 ≤ t0.val) :
    WProper r mA mB t0 0 := by
  have hri : ∀ i, i < t0 → r i < 1 := fun i hi =>
    (lt_one_iff_of_sorted n r hmono i).mpr (by rw [← ht0]; exact hi)
  have hρ : 1 ≤ r t0 := by
    by_contra hc
    have := (lt_one_iff_of_sorted n r hmono t0).mp (not_le.mp hc)
    omega
  by_contra hnot
  unfold WProper at hnot
  push Not at hnot
  obtain ⟨i, hi, hai⟩ := hnot
  have hi' : i.val < t0.val := hi
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  have hapos : 0 < avec r mA mB t0 0 i := by
    rcases Nat.eq_zero_or_pos (avec r mA mB t0 0 i) with h | h
    · rw [h] at hai
      exact absurd (hr i) (not_lt.mpr (by simpa using hai))
    · exact h
  have hbi : mB / t0.val ≤ bvec mB t0 0 i := by
    unfold bvec
    rw [if_pos hi, Nat.sub_zero]
    exact Nat.le_add_right _ _
  -- every agent from the pivot on holds more than `mB / t0` chores of type `A`
  have hbig : ∀ j, t0 ≤ j → mB / t0.val + 1 ≤ avec r mA mB t0 0 j := by
    intro j hj
    have h := wf_strict n (r t0) (bvec mB t0 0) mA i hapos j (hi.trans_le hj)
    have hbj : bvec mB t0 0 j = 0 := by
      rcases hj.lt_or_eq with h' | h'
      · exact bvec_gt mB t0 0 j h'
      · rw [← h', bvec_self]
    rw [hbj] at h
    change (avec r mA mB t0 0 i : ℝ) - 1 + _ < avec r mA mB t0 0 j + _ at h
    have c1 : (1 : ℝ) ≤ avec r mA mB t0 0 i := by exact_mod_cast hapos
    have c2 : (0 : ℝ) ≤ bvec mB t0 0 i := Nat.cast_nonneg _
    have c3 := mul_le_mul_of_nonneg_right hρ c2
    have : (bvec mB t0 0 i : ℝ) < avec r mA mB t0 0 j := by push_cast at h; linarith
    have : bvec mB t0 0 i < avec r mA mB t0 0 j := by exact_mod_cast this
    omega
  have hs : ∑ j, avec r mA mB t0 0 j = mA := wf_sum n (r t0) _ hne mA
  have hle : (n - t0.val) * (mB / t0.val + 1) ≤ mA := by
    calc (n - t0.val) * (mB / t0.val + 1) = ∑ _j ∈ Ici t0, (mB / t0.val + 1) := by
          rw [sum_const, Fin.card_Ici, smul_eq_mul]
      _ ≤ ∑ j ∈ Ici t0, avec r mA mB t0 0 j := sum_le_sum fun j hj => hbig j (mem_Ici.mp hj)
      _ ≤ ∑ j, avec r mA mB t0 0 j := sum_le_sum_of_subset (subset_univ _)
      _ = mA := hs
  have hlt : mB < (mB / t0.val + 1) * t0.val := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hpos
  have hn0 : 0 < n - t0.val := Nat.sub_pos_of_lt t0.isLt
  have f1 := Nat.mul_le_mul_right t0.val hle
  have f2 := Nat.mul_lt_mul_of_pos_left hlt hn0
  have f3 : (n - t0.val) * (mB / t0.val + 1) * t0.val =
      (n - t0.val) * ((mB / t0.val + 1) * t0.val) := Nat.mul_assoc _ _ _
  have f4 : (n - t0.val) * mB = mB * (n - t0.val) := Nat.mul_comm _ _
  omega

theorem bvec_sum (n mB : ℕ) (t : Fin n) (k : ℕ) (hk : k ≤ mB) (h0 : t.val = 0 → k = mB) :
    ∑ i, bvec mB t k i = mB := by
  have e1 : ∀ i : Fin n, bvec mB t k i = (fun x : ℕ => if x < t.val then
      (mB - k) / t.val + (if x < (mB - k) % t.val then 1 else 0)
      else if x = t.val then k else 0) i.val := by
    intro i
    unfold bvec
    simp only [Fin.lt_def, Fin.ext_iff]
  refine (sum_congr rfl fun i _ => e1 i).trans ((Fin.sum_univ_eq_sum_range (fun x : ℕ =>
    if x < t.val then (mB - k) / t.val + (if x < (mB - k) % t.val then 1 else 0)
    else if x = t.val then k else 0) n).trans ?_)
  have hsub : range (t.val + 1) ⊆ range n := range_subset_range.mpr t.isLt
  rw [← sum_subset hsub fun x _ hx => by
    rw [mem_range] at hx
    rw [if_neg (by omega), if_neg (by omega)]]
  rw [sum_range_succ, if_neg (lt_irrefl _), if_pos rfl,
    sum_congr rfl fun x hx => if_pos (mem_range.mp hx)]
  rcases Nat.eq_zero_or_pos t.val with h | h
  · rw [h, range_zero, sum_empty, h0 h, Nat.zero_add]
  · have hml := Nat.mod_lt (mB - k) h
    have hdm := Nat.div_add_mod (mB - k) t.val
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_boole]
    have : (range t.val).filter (fun x => x < (mB - k) % t.val) = range ((mB - k) % t.val) := by
      ext x
      simp only [mem_filter, mem_range]
      omega
    rw [this, card_range]
    simp only [Nat.cast_id]
    omega

/-- Walking the path `W(t, k)` from a proper allocation reaches a proper EFX one. -/
theorem walk (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r) (d : ℕ) :
    ∀ t : Fin n, t.val + d + 1 = n → 1 ≤ r t → ∀ k, k ≤ mB / (t.val + 1) → WProper r mA mB t k →
      ∃ (t : Fin n) (k : ℕ), k ≤ mB ∧ (t.val = 0 → k = mB) ∧ WProper r mA mB t k ∧
        IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  induction d with
  | zero =>
    intro t htn hρ k hk hX
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
    induction c generalizing k with
    | zero =>
      have hke : k = mB / (t.val + 1) := by omega
      rw [hke] at hX
      exact ⟨t, _, Nat.div_le_self _ _, fun h => by rw [h, Nat.zero_add, Nat.div_one], hX,
        lemma_4_4_final n mA mB r hr hmono t hρ hX (by omega)⟩
    | succ c ih =>
      by_cases hX' : WProper r mA mB t (k + 1)
      · exact ih (k + 1) (by omega) hX' (by omega)
      · have ht : 1 ≤ t.val := by
          by_contra h
          exact hX' fun i hi => absurd (Fin.lt_def.mp hi) (by omega)
        exact ⟨t, k, hk.trans (Nat.div_le_self _ _), fun h => by omega, hX,
          lemma_4_3 n mA mB r hr hmono t ht hρ k (by omega) hX hX'⟩
  | succ d ihd =>
    intro t htn hρ k hk hX
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hk
    induction c generalizing k with
    | zero =>
      have hke : k = mB / (t.val + 1) := by omega
      rw [hke] at hX
      rcases le_or_gt (r t) (avec r mA mB t (mB / (t.val + 1)) t) with hat | hat
      · exact ⟨t, _, Nat.div_le_self _ _, fun h => by rw [h, Nat.zero_add, Nat.div_one], hX,
          lemma_4_4_efx n mA mB r hr hmono t hρ hX hat⟩
      · have hlt : t.val + 1 < n := by omega
        have hle : t ≤ (⟨t.val + 1, hlt⟩ : Fin n) := Fin.le_def.mpr (Nat.le_succ _)
        exact ihd ⟨t.val + 1, hlt⟩ (by simp only; omega) (hρ.trans (hmono hle)) 0 (Nat.zero_le _)
          (lemma_4_4_pass n mA mB r hr hmono t hρ hX hat _ rfl)
    | succ c ih =>
      by_cases hX' : WProper r mA mB t (k + 1)
      · exact ih (k + 1) (by omega) hX' (by omega)
      · have ht : 1 ≤ t.val := by
          by_contra h
          exact hX' fun i hi => absurd (Fin.lt_def.mp hi) (by omega)
        exact ⟨t, k, hk.trans (Nat.div_le_self _ _), fun h => by omega, hX,
          lemma_4_3 n mA mB r hr hmono t ht hρ k (by omega) hX hX'⟩

/-- The sorted, normalized case. -/
theorem sorted_case (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (h1 : 1 ≤ n - (univ.filter fun i => r i < 1).card)
    (h2 : mA * (univ.filter fun i => r i < 1).card ≤
      mB * (n - (univ.filter fun i => r i < 1).card)) :
    ∃ a b : Fin n → ℕ, IsCompleteAlloc mA mB a b ∧ IsEFX (fun _ => 1) r a b ∧
      IsPO mA mB (fun _ => 1) r a b := by
  obtain ⟨T, hT⟩ : ∃ T, T = (univ.filter fun i => r i < 1).card := ⟨_, rfl⟩
  rw [← hT] at h1 h2
  have hTn : T < n := by omega
  have hρ : 1 ≤ r ⟨T, hTn⟩ := by
    by_contra hc
    have := (lt_one_iff_of_sorted n r hmono ⟨T, hTn⟩).mp (not_le.mp hc)
    simp only at this
    omega
  have hW : WProper r mA mB ⟨T, hTn⟩ 0 := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exact fun i hi => absurd (Fin.lt_def.mp hi) (by simp only; omega)
    · exact start_proper n mA mB r hr hmono ⟨T, hTn⟩ hT h2 h
  obtain ⟨t, k, hk, h0, hX, hE⟩ := walk n mA mB r hr hmono (n - T - 1) ⟨T, hTn⟩
    (by simp only; omega) hρ 0 (Nat.zero_le _) hW
  have hc : IsCompleteAlloc mA mB (avec r mA mB t k) (bvec mB t k) :=
    ⟨wf_sum n (r t) _ ⟨t, mem_univ t⟩ mA, bvec_sum n mB t k hk h0⟩
  exact ⟨_, _, hc, hE, proposition_3_1 n mA mB r hr hmono _ _ hc t
    ⟨hX, fun j hj => by rw [bvec_gt mB t k j hj]; simp⟩⟩

/-- Sorting the agents by cost ratio and rescaling reduces to the sorted case. -/
theorem oriented_case (n mA mB : ℕ) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (h1 : 1 ≤ n - (univ.filter fun i => β i / α i < 1).card)
    (h2 : mA * (univ.filter fun i => β i / α i < 1).card ≤
      mB * (n - (univ.filter fun i => β i / α i < 1).card)) :
    ∃ a b : Fin n → ℕ, IsCompleteAlloc mA mB a b ∧ IsEFX α β a b ∧ IsPO mA mB α β a b := by
  let r0 : Fin n → ℝ := fun i => β i / α i
  let σ : Equiv.Perm (Fin n) := Tuple.sort r0
  have hcard : (univ.filter fun i => (r0 ∘ σ) i < 1).card =
      (univ.filter fun i => β i / α i < 1).card := by
    refine card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change r0 (σ (σ.symm j)) < 1
      rw [σ.apply_symm_apply]
      exact (mem_filter.mp hj).2
  obtain ⟨a, b, hc, hE, hP⟩ := sorted_case n mA mB (r0 ∘ σ) (fun i => div_pos (hβ _) (hα _))
    (Tuple.monotone_sort r0) (by rw [hcard]; exact h1) (by rw [hcard]; exact h2)
  have ea : (fun i => (α ∘ σ) i * 1) = α ∘ σ := by funext i; exact mul_one _
  have eb : (fun i => (α ∘ σ) i * (r0 ∘ σ) i) = β ∘ σ := by
    funext i
    exact mul_div_cancel₀ _ (hα (σ i)).ne'
  have hs := scale_invariance n mA mB (fun _ => 1) (r0 ∘ σ) (α ∘ σ) (fun i => hα (σ i)) a b
  rw [ea, eb] at hs
  have ha : (a ∘ σ.symm) ∘ σ = a := by funext i; simp
  have hb : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  have hp := perm_invariance n mA mB σ α β (a ∘ σ.symm) (b ∘ σ.symm)
  rw [ha, hb] at hp
  refine ⟨a ∘ σ.symm, b ∘ σ.symm, ⟨?_, ?_⟩, hp.1.mp (hs.1.mpr hE), hp.2.mp (hs.2.mpr hP)⟩
  · exact (Equiv.sum_comp σ.symm a).trans hc.1
  · exact (Equiv.sum_comp σ.symm b).trans hc.2

end Davidiuk2026Chores

open Finset Davidiuk2026Chores

theorem solution (n mA mB : ℕ) (hn : 1 ≤ n) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) :
    ∃ a b : Fin n → ℕ, IsCompleteAlloc mA mB a b ∧ IsEFX α β a b ∧ IsPO mA mB α β a b := by
  rcases orientation n mA mB hn (fun i => β i / α i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact oriented_case n mA mB α β hα hβ h1 h2
  · have hf : (univ.filter fun i => 1 < β i / α i) = univ.filter fun i => α i / β i < 1 :=
      filter_congr fun i _ => by rw [one_lt_div (hα i), div_lt_one (hβ i)]
    rw [hf] at h1 h2
    obtain ⟨b, a, hc, hE, hP⟩ := oriented_case n mB mA β α hβ hα h1 h2
    have hs := swap_types n mA mB α β a b
    exact ⟨a, b, ⟨hc.2, hc.1⟩, hs.1.mp hE, hs.2.mp hP⟩
