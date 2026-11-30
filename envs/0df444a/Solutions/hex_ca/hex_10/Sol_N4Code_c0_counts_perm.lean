-- Prove2me | solution 1 for N4Code.c0_counts_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:40.13632+00:00
-- url     : https://prove2.me/submissions/17cff316-d200-4cd0-a51e-30bba3184c6e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d1.hex_3b.Thm_N4Code_count_356_perm_equiv

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') (h3 : count C' 3 = 0)
    (h5 : Odd (count C' 5)) (h6 : Odd (count C' 6)) :
    (count C 3 = 0 ∧ Odd (count C 5) ∧ Odd (count C 6)) ∨
    (count C 5 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
    (count C 6 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by
  rcases count_356_perm_equiv hC hC' h with hp | hp | hp | hp | hp | hp
  · -- (0, a, b)
    have hc3 : count C 3 = 0 := by simpa [h3] using congrArg Prod.fst hp
    have hc5 : count C 5 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc6 : count C 6 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    left
    exact ⟨hc3, by rw [hc5]; exact h5, by rw [hc6]; exact h6⟩
  · -- (a, 0, b)
    have hc5 : count C 5 = 0 := by simpa [h3] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc3 : count C 3 = count C' 5 := by simpa using congrArg Prod.fst hp
    have hc6 : count C 6 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    right; left
    exact ⟨hc5, by rw [hc3]; exact h5, by rw [hc6]; exact h6⟩
  · -- (b, a, 0)
    have hc6 : count C 6 = 0 := by simpa [h3] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    have hc3 : count C 3 = count C' 6 := by simpa using congrArg Prod.fst hp
    have hc5 : count C 5 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    right; right
    exact ⟨hc6, by rw [hc3]; exact h6, by rw [hc5]; exact h5⟩
  · -- (a, b, 0)
    have hc6 : count C 6 = 0 := by simpa [h3] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    have hc3 : count C 3 = count C' 5 := by simpa using congrArg Prod.fst hp
    have hc5 : count C 5 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    right; right
    exact ⟨hc6, by rw [hc3]; exact h5, by rw [hc5]; exact h6⟩
  · -- (b, 0, a)
    have hc5 : count C 5 = 0 := by simpa [h3] using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc3 : count C 3 = count C' 6 := by simpa using congrArg Prod.fst hp
    have hc6 : count C 6 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    right; left
    exact ⟨hc5, by rw [hc3]; exact h6, by rw [hc6]; exact h5⟩
  · -- (0, b, a)
    have hc3 : count C 3 = 0 := by simpa [h3] using congrArg Prod.fst hp
    have hc5 : count C 5 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc6 : count C 6 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    left
    exact ⟨hc3, by rw [hc5]; exact h6, by rw [hc6]; exact h5⟩
end N4Code
