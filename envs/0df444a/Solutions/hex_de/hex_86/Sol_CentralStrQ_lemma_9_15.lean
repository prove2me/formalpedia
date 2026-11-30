-- Prove2me | solution 1 for CentralStrQ.lemma_9_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:24.787631+00:00
-- url     : https://prove2.me/submissions/bdb19481-6dfc-460c-a930-7890f3db65cf

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet

set_option autoImplicit false

namespace CSQF11P
open CentralStrQ

theorem per_core {β : Type} (f : ℕ → β) (n : ℕ) : ∀ (s a b : ℕ), a + b = s → 1 ≤ a → 1 ≤ b →
    a + b ≤ n → (∀ k, k + a < n → f k = f (k + a)) → (∀ k, k + b < n → f k = f (k + b)) →
    f (a - 1) = f (b - 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs ha hb hn pa pb
    rcases lt_trichotomy a b with h | h | h
    · have pc : ∀ k, k + (b - a) < n → f k = f (k + (b - a)) := by
        intro k hk
        by_cases hkb : k + b < n
        · rw [pb k hkb, pa (k + (b - a)) (by omega), show k + (b - a) + a = k + b by omega]
        · have e1 := pa (k - a) (by omega)
          have e2 := pb (k - a) (by omega)
          rw [show k - a + a = k by omega] at e1
          rw [← e1, e2, show k - a + b = k + (b - a) by omega]
      have := ih b (by omega) a (b - a) (by omega) ha (by omega) (by omega) pa pc
      rw [this, pa (b - a - 1) (by omega), show b - a - 1 + a = b - 1 by omega]
    · subst h; rfl
    · have pc : ∀ k, k + (a - b) < n → f k = f (k + (a - b)) := by
        intro k hk
        by_cases hka : k + a < n
        · rw [pa k hka, pb (k + (a - b)) (by omega), show k + (a - b) + b = k + a by omega]
        · have e1 := pb (k - b) (by omega)
          have e2 := pa (k - b) (by omega)
          rw [show k - b + b = k by omega] at e1
          rw [← e1, e2, show k - b + a = k + (a - b) by omega]
      have := ih a (by omega) (a - b) b (by omega) (by omega) hb (by omega) pc pb
      rw [← this, pb (a - b - 1) (by omega), show a - b - 1 + b = a - 1 by omega]

theorem factor_getElem? {α : Type} (T : List α) (i k m : ℕ) :
    (factor T i k)[m]? = if m < k - i then T[i - 1 + m]? else none := by
  unfold factor
  rw [List.getElem?_take]
  split_ifs <;> simp [List.getElem?_drop]

theorem per_spec {α : Type} [LinearOrder α] (S : List α) (h : 0 < S.length) :
    IsPeriod S (per S) := by
  unfold per; rw [dif_pos h]; exact Nat.find_spec (⟨S.length, isPeriod_length S h⟩ : ∃ p, IsPeriod S p)

theorem window_period {α : Type} [LinearOrder α] (T : List α) (τ i : ℕ) (hτ : 1 ≤ τ)
    (hi : i ∈ periodicPositions τ T) :
    1 ≤ per (factor T i (i + 3 * τ - 1)) ∧ 3 * per (factor T i (i + 3 * τ - 1)) ≤ τ ∧
      ∀ k, k + per (factor T i (i + 3 * τ - 1)) < 3 * τ - 1 →
        T[i - 1 + k]? = T[i - 1 + k + per (factor T i (i + 3 * τ - 1))]? := by
  unfold periodicPositions at hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi
  obtain ⟨⟨hi1, hi2⟩, hper⟩ := hi
  generalize hS : factor T i (i + 3 * τ - 1) = S at hper ⊢
  have hlen : S.length = 3 * τ - 1 := by
    rw [← hS]; unfold factor; simp only [List.length_take, List.length_drop]; omega
  obtain ⟨h1, h2, h3⟩ := per_spec S (by omega)
  refine ⟨h1, hper, ?_⟩
  intro k hk
  have := h3 (k + 1) (by rw [Finset.mem_Icc]; omega)
  have hget : ∀ m, S[m]? = if m < i + 3 * τ - 1 - i then T[i - 1 + m]? else none := by
    intro m; rw [← hS, factor_getElem?]
  rw [show k + 1 - 1 = k by omega, show k + 1 + per S - 1 = k + per S by omega,
    hget, hget, if_pos (by omega), if_pos (by omega)] at this
  rw [this, Nat.add_assoc]

end CSQF11P

open CentralStrQ

theorem solution {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (hτ : 1 ≤ τ)
    (hτN : 3 * τ ≤ T.length) (j p : ℕ)
    (hj : j ∈ Finset.Icc 2 (T.length - (3 * τ - 1) + 1))
    (hp : p ∈ Finset.Icc 2 (T.length - (3 * τ - 1) + 1))
    (hjR : j - 1 ∈ periodicPositions τ T) (hpR : p - 1 ∈ periodicPositions τ T)
    (heq : factor T j (j + (3 * τ - 1)) = factor T p (p + (3 * τ - 1))) :
    T[j - 2]? = T[p - 2]? := by
  simp only [Finset.mem_Icc] at hj hp
  obtain ⟨rj1, rj2, rjP⟩ := CSQF11P.window_period T τ (j - 1) hτ hjR
  obtain ⟨rp1, rp2, rpP⟩ := CSQF11P.window_period T τ (p - 1) hτ hpR
  set rj := per (factor T (j - 1) (j - 1 + 3 * τ - 1))
  set rp := per (factor T (p - 1) (p - 1 + 3 * τ - 1))
  have hE : ∀ k, k < 3 * τ - 1 → T[j - 1 + k]? = T[p - 1 + k]? := by
    intro k hk
    have := congrArg (fun L => L[k]?) heq
    simp only [CSQF11P.factor_getElem?] at this
    rwa [if_pos (by omega), if_pos (by omega)] at this
  let f : ℕ → Option α := fun k => T[j - 1 + k]?
  have pa : ∀ k, k + rj < 3 * τ - 2 → f k = f (k + rj) := by
    intro k hk
    have := rjP (k + 1) (by omega)
    simp only [f]
    rw [show j - 1 - 1 + (k + 1) = j - 1 + k by omega, Nat.add_assoc] at this
    exact this
  have pb : ∀ k, k + rp < 3 * τ - 2 → f k = f (k + rp) := by
    intro k hk
    have := rpP (k + 1) (by omega)
    simp only [f]
    rw [hE k (by omega), hE (k + rp) (by omega)]
    rw [show p - 1 - 1 + (k + 1) = p - 1 + k by omega, Nat.add_assoc] at this
    exact this
  have core := CSQF11P.per_core f (3 * τ - 2) (rj + rp) rj rp rfl rj1 rp1 (by omega) pa pb
  have ej := rjP 0 (by omega)
  have ep := rpP 0 (by omega)
  simp only [f] at core
  rw [show j - 2 = j - 1 - 1 + 0 by omega, ej, show j - 1 - 1 + 0 + rj = j - 1 + (rj - 1) by omega,
    core, hE (rp - 1) (by omega), show p - 2 = p - 1 - 1 + 0 by omega, ep,
    show p - 1 - 1 + 0 + rp = p - 1 + (rp - 1) by omega]
