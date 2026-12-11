-- Prove2me | solution 1 for SunflowerBehrendV2.behrend_shell_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:26:35.120256+00:00
-- url     : https://prove2.me/submissions/bece423b-3236-42c7-b082-8d83e2438940

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (shell : α → Nat) (S : List α) (K : Nat)
    (hbound : ∀ x ∈ S, shell x ≤ K) :
    ∃ R : Nat, R ≤ K ∧ S.length ≤ (K + 1) * shellCount shell S R := by
  have hc : ∀ (a : α) (t : List α) (r : Nat), shellCount shell (a :: t) r
      = shellCount shell t r + (if shell a = r then 1 else 0) := by
    intro a t r
    unfold shellCount
    simp only [List.filter_cons]
    by_cases h : shell a = r <;> simp [h]
  have hs : ∀ (a : α) (t : List α) (k : Nat), sumShellCounts shell (a :: t) k
      = sumShellCounts shell t k + (if shell a ≤ k then 1 else 0) := by
    intro a t k
    induction k with
    | zero =>
      simp only [sumShellCounts, hc]
      by_cases h : shell a = 0 <;> simp [h] <;> omega
    | succ k ih =>
      simp only [sumShellCounts, hc, ih]
      by_cases h2 : shell a ≤ k
      · rw [if_pos h2, if_neg (by omega), if_pos (by omega)]; omega
      · by_cases h1 : shell a = k + 1
        · rw [if_neg h2, if_pos h1, if_pos (by omega)]; omega
        · rw [if_neg h2, if_neg h1, if_neg (by omega)]; omega
  have key : ∀ (L : List α) (k : Nat), (∀ x ∈ L, shell x ≤ k) → sumShellCounts shell L k = L.length := by
    intro L k
    induction L with
    | nil =>
      intro _
      induction k with
      | zero => simp [sumShellCounts, shellCount]
      | succ k ih => simp [sumShellCounts, shellCount] at *; exact ih
    | cons a t ih =>
      intro h
      rw [hs, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      have := h a List.mem_cons_self
      simp [this]
  have hsum := key S K hbound
  refine Classical.byContradiction (fun hcon => ?_)
  have hlt : ∀ R, R ≤ K → (K + 1) * shellCount shell S R < S.length := by
    intro R hR
    apply Classical.byContradiction
    intro hn
    exact hcon ⟨R, hR, by omega⟩
  have bound : ∀ j, j ≤ K → (K + 1) * sumShellCounts shell S j ≤ (j + 1) * (S.length - 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have := hlt 0 hj
      simp only [sumShellCounts]
      omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlt (j + 1) hj
      simp only [sumShellCounts]
      rw [Nat.mul_add]
      have : (j + 1 + 1) * (S.length - 1) = (j + 1) * (S.length - 1) + (S.length - 1) := by
        rw [Nat.add_mul]; simp
      omega
  have hb := bound K (Nat.le_refl _)
  rw [hsum] at hb
  have h0 := hlt 0 (Nat.zero_le _)
  have : 0 < S.length := by omega
  have h3 : (K + 1) * (S.length - 1) < (K + 1) * S.length := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
