-- Prove2me | solution 1 for Cycbp.block_small
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:03:13.279902+00:00
-- url     : https://prove2.me/submissions/88d60c80-9b89-4223-a2de-55e7b196a10e

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_25.hex_2d.Thm_Cycbp_PP2_of_S2

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

/-- A `k`-path given by vertex positions `g 0, …, g (k−1)` (all `< n`). -/
theorem hasKPath_of_vals {n k : ℕ} {G : SimpleGraph (Fin n)} (g : ℕ → ℕ) (hk : 0 < k)
    (hlt : ∀ t, t < k → g t < n)
    (hadj : ∀ t (h : t + 1 < k), G.Adj ⟨g t, hlt t (by omega)⟩ ⟨g (t + 1), hlt _ h⟩)
    (hinj : ∀ t₁ t₂, t₁ < k → t₂ < k → g t₁ = g t₂ → t₁ = t₂)
    (x y : Fin n) (hx : g 0 = x.val) (hy : g (k - 1) = y.val) : HasKPath G k x y := by
  let f : ℕ → Fin n := fun t => if h : t < k then ⟨g t, hlt t h⟩ else x
  refine IsPathFn.hasKPath (f := f) ⟨hk, ?_, ?_, ?_, ?_⟩
  · simp only [f, hk, dite_true]; ext; exact hx
  · simp only [f, show k - 1 < k by omega, dite_true]; ext; exact hy
  · intro t ht
    simp only [f, show t < k by omega, ht, dite_true]
    exact hadj t ht
  · intro t₁ t₂ h₁ h₂ e
    simp only [f, h₁, h₂, dite_true] at e
    exact hinj t₁ t₂ h₁ h₂ (congrArg Fin.val e)

/-- **Lemma "facts about S_2" (b).** `{1, …, 2b} ⊆ S_2` (k odd, so b even). -/
theorem S2_of_le {k e : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (h1 : 1 ≤ e)
    (h2 : e ≤ 2 * (k - 1)) : S2 k e := by
  rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
  · by_cases hb : e ≤ k - 1
    · -- s = 0, t = e
      exact ⟨0, (k - 1 + e) / 2, (k - 1 - e) / 2, by omega, by omega, h1⟩
    · -- s = 2, t = e − 2b ≤ 0
      refine ⟨2, (e - (k - 1) - 2) / 2, (3 * (k - 1) - 2 - e) / 2, by omega, by omega, h1⟩
  · -- s = 1, t = e − b
    exact ⟨1, (e - 1) / 2, (2 * (k - 1) - 1 - e) / 2, by omega, by omega, h1⟩

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lemma "building blocks" (2).** For `n ≥ 2b` and `i ≥ 2`: every difference `1 ≤ y − x ≤ 2b·b^{i−2}`
is an edge of `P_n^i`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val →
      y.val - x.val ≤ 2 * (k - 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y hxy hd
    simp only [Nat.sub_self, pow_zero, mul_one] at hd
    exact PP2_of_S2 hk5 hodd hn hxy (S2_of_le hk5 hodd (by omega) hd)
  | succ i hi ih =>
    intro x y hxy hd
    set T := (k - 1) ^ (i - 2) with hT
    have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
    have hpow : (k - 1) ^ (i + 1 - 2) = (k - 1) * T := by
      rw [show i + 1 - 2 = (i - 2) + 1 by omega, pow_succ, hT, mul_comm]
    rw [hpow] at hd
    by_cases hsmall : y.val - x.val ≤ 2 * (k - 1) * T
    · exact proc_mono k _ (by omega) (ih x y hxy hsmall)
    -- split d into b parts q or q + 1, with d = b·q + r
    obtain ⟨d, hdd⟩ : ∃ d, d = y.val - x.val := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = d / (k - 1) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = d % (k - 1) := ⟨_, rfl⟩
    have hdqr : (k - 1) * q + r = d := by rw [hq, hr]; exact Nat.div_add_mod d (k - 1)
    have hrb : r < k - 1 := by rw [hr]; exact Nat.mod_lt _ (by omega)
    have hbT : k - 1 ≤ 2 * (k - 1) * T := by
      have := Nat.mul_le_mul_left (2 * (k - 1)) hT1; omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, Nat.mul_zero] at hdqr
      omega
    -- each part is at most 2bT
    have hq2 : q + (if 0 < r then 1 else 0) ≤ 2 * (k - 1) * T := by
      by_contra hc
      have h3 : 2 * (k - 1) * T + 1 ≤ q + (if 0 < r then 1 else 0) := by omega
      have h4 : (k - 1) * (2 * (k - 1) * T) < d := by
        split_ifs at h3 with hr0
        · have := Nat.mul_le_mul_left (k - 1) (show 2 * (k - 1) * T ≤ q by omega); omega
        · have := Nat.mul_le_mul_left (k - 1) (show 2 * (k - 1) * T + 1 ≤ q by omega)
          rw [Nat.mul_succ] at this; omega
      have h5 : d ≤ (k - 1) * (2 * (k - 1) * T) := by
        have : 2 * (k - 1) * ((k - 1) * T) = (k - 1) * (2 * (k - 1) * T) := by ring
        omega
      omega
    let g : ℕ → ℕ := fun t => x.val + t * q + min t r
    have m1 : ∀ t, (t + 1) * q = t * q + q := fun t => Nat.succ_mul t q
    have gstep : ∀ t, g t < g (t + 1) := fun t => by simp only [g]; have := m1 t; omega
    have gmono : ∀ t₁ t₂, t₁ < t₂ → g t₁ < g t₂ := by
      intro t₁ t₂ h12
      induction t₂, h12 using Nat.le_induction with
      | base => exact gstep t₁
      | succ t₂ h ihm => exact lt_trans ihm (gstep t₂)
    have gend : g (k - 1) = y.val := by
      simp only [g]; have : min (k - 1) r = r := by omega
      rw [this]; omega
    have glt : ∀ t, t < k → g t < n := fun t ht => by
      have := y.isLt
      rcases Nat.lt_or_ge t (k - 1) with h | h
      · have := gmono t (k - 1) h; omega
      · rw [show t = k - 1 by omega, gend]; exact y.isLt
    have hxyne : x ≠ y := fun e => by rw [e] at hxy; omega
    rw [PP, proc_succ]
    refine Or.inr ⟨hxyne, hasKPath_of_vals g (by omega) glt ?_ ?_ x y (by simp [g]) gend⟩
    · intro t ht
      refine ih ⟨g t, glt t (by omega)⟩ ⟨g (t + 1), glt _ ht⟩ (gmono t (t + 1) (by omega)) ?_
      show g (t + 1) - g t ≤ 2 * (k - 1) * T
      simp only [g]
      have := m1 t
      split_ifs at hq2 <;> omega
    · intro t₁ t₂ h₁ h₂ e
      rcases lt_trichotomy t₁ t₂ with h | h | h
      · have := gmono t₁ t₂ h; omega
      · exact h
      · have := gmono t₂ t₁ h; omega
