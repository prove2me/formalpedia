-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.companion_matrix_gershgorin_cauchy_bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:12:17.913634+00:00
-- url     : https://prove2.me/submissions/f17c15a3-d893-4783-acb5-629d71bb110f

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (a : Nat → Int) (M : Int) (d i : Nat)
    (hi1 : 1 ≤ i) (hid : i ≤ d) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let reach := absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i;
    reach = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) ∧
    reach ≤ 1 + M ∧
    (i = 1 → reach + 1 ≤ 1 + M) := by
  intro reach
  have C : ∀ n, n ≤ d → sum1 (fun j => if j = i then 0 else absInt (companionMat a d i j)) n
      = (if d ≤ n ∧ i ≠ d then absInt (a (i-1)) else 0) + (if 2 ≤ i ∧ i - 1 ≤ n then 1 else 0) := by
    intro n
    induction n with
    | zero => intro _; simp [sum1]; omega
    | succ n ih =>
      intro hn
      simp only [sum1]
      rw [ih (by omega)]
      by_cases h1 : n + 1 = i
      · subst h1
        simp only [if_true]
        split_ifs <;> first | omega | simp
      · simp only [if_neg h1, companionMat]
        by_cases h2 : n + 1 = d
        · subst h2
          simp only [if_true]
          have : i ≠ n + 1 := fun h => h1 h.symm
          simp only [absInt]
          split_ifs <;> first | omega | (simp; done) | skip
        · simp only [if_neg h2]
          by_cases h3 : i = n + 1 + 1
          · subst h3
            simp [absInt]
            split_ifs <;> first | omega | simp
          · simp only [if_neg h3, absInt]
            split_ifs <;> first | omega | simp
  have hr : reach = absInt (companionMat a d i i) + sum1 (fun j => if j = i then 0 else absInt (companionMat a d i j)) d := rfl
  rw [C d le_rfl] at hr
  have hd : absInt (companionMat a d i i) = if i = d then absInt (a (i-1)) else 0 := by
    simp only [companionMat]
    split_ifs with h h'
    · simp only [absInt]; split_ifs <;> omega
    · omega
    · simp [absInt]
  rw [hd] at hr
  have hb' : absInt (a (i-1)) ≤ M := hb (i-1) (by omega)
  have hnn : 0 ≤ absInt (a (i-1)) := by simp only [absInt]; split_ifs <;> omega
  by_cases h1 : i = 1
  · subst h1
    have h0 : (1 - 1 : Nat) = 0 := rfl
    rw [h0] at hr hb' hnn
    simp only [if_true]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hr] <;> split_ifs <;> omega
  · have h2 : 2 ≤ i := by omega
    simp only [if_neg h1]
    refine ⟨?_, ?_, ?_⟩ <;> first | (intro; omega) | (rw [hr]; split_ifs <;> omega)
