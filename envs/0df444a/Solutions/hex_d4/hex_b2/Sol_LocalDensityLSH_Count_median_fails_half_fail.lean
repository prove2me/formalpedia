-- Prove2me | solution 1 for LocalDensityLSH.Count.median_fails_half_fail
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:39:10.690662+00:00
-- url     : https://prove2.me/submissions/df670910-a718-4b5e-bb08-fdae20018023

import Mathlib
import Definitions.hex_04.hex_ef.Def_LocalDensityLSH_Count_Model
import Definitions.hex_44.hex_04.Def_LocalDensityLSH_Count_Estimator

open LocalDensityLSH.Count

theorem solution {M : ℕ} (e : Fin M → ℝ) (c r : ℝ)
    (h : r < |median e - c|) :
    (M : ℝ) / 2 ≤ ((Finset.univ.filter (fun m => r < |e m - c|)).card : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  set L := (List.ofFn e).insertionSort (· ≤ ·) with hL
  have hperm : L.Perm (List.ofFn e) := List.perm_insertionSort _ _
  have hsorted : L.Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlen : L.length = M := by rw [hperm.length_eq, List.length_ofFn]
  set k := (M - 1) / 2 with hk
  have hkL : k < L.length := by omega
  have hmed : median e = L[k] := by
    unfold median
    rw [← hL, List.getD_eq_getElem _ _ hkL]
  have hcount : ((Finset.univ.filter (fun m => r < |e m - c|)).card : ℕ)
      = L.countP (fun y => decide (r < |y - c|)) := by
    rw [hperm.countP_eq, ← Multiset.coe_countP, ← Fin.univ_val_map, Multiset.countP_map]; rfl
  have hdrop : ∀ y ∈ L.drop k, L[k] ≤ y := by
    intro y hy
    have hpd : (L.drop k).Pairwise (· ≤ ·) := hsorted.sublist (List.drop_sublist _ _)
    rw [List.drop_eq_getElem_cons hkL] at hy hpd
    rcases List.mem_cons.1 hy with rfl | hy
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hpd hy
  have htake : ∀ y ∈ L.take (k + 1), y ≤ L[k] := by
    intro y hy
    have hpt : (L.take (k + 1)).Pairwise (· ≤ ·) := hsorted.sublist (List.take_sublist _ _)
    rw [List.take_succ_eq_append_getElem hkL] at hy hpt
    rcases List.mem_append.1 hy with hy | hy
    · exact (List.pairwise_append.1 hpt).2.2 y hy _ (List.mem_singleton_self _)
    · rw [List.mem_singleton.1 hy]
  rw [hcount]
  rw [hmed] at h
  rcases lt_abs.1 h with h1 | h1
  ·
    have hle : (L.drop k).countP (fun y => decide (r < |y - c|)) = (L.drop k).length := by
      rw [List.countP_eq_length]
      intro y hy
      have := hdrop y hy
      simp only [decide_eq_true_eq]
      exact lt_abs.2 (Or.inl (by linarith))
    have hsub := (List.drop_sublist k L).countP_le (p := fun y => decide (r < |y - c|))
    rw [hle, List.length_drop, hlen] at hsub
    have : (M : ℝ) / 2 ≤ ((M - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have h2 : 2 * k + 1 ≤ M := by omega
      have : (2 * k : ℝ) + 1 ≤ M := by exact_mod_cast h2
      linarith
    exact this.trans (by exact_mod_cast hsub)
  ·
    have hle : (L.take (k + 1)).countP (fun y => decide (r < |y - c|)) = (L.take (k + 1)).length := by
      rw [List.countP_eq_length]
      intro y hy
      have := htake y hy
      simp only [decide_eq_true_eq]
      exact lt_abs.2 (Or.inr (by linarith))
    have hsub := (List.take_sublist (k + 1) L).countP_le (p := fun y => decide (r < |y - c|))
    rw [hle, List.length_take, hlen, min_eq_left (by omega)] at hsub
    have : (M : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) := by
      have : M ≤ 2 * (k + 1) := by omega
      have : (M : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact this.trans (by exact_mod_cast hsub)
