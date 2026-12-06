-- Prove2me | solution 1 for ssc_d1_odd_order
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:31.687302+00:00
-- url     : https://prove2.me/submissions/b1adb171-b806-4aab-94a1-57b054d6687b

import Definitions.hex_08.hex_f2.Def_SscExplicitRows


theorem solution (i : ℕ) (h : ℤ) (existsOdd : ∃ u : ℕ, u ≤ i ∧ ∃ d : ℤ, Odd d ∧ h=2^u*d) :
    let v := Ssc.D1.oddOrder i h
    v ≤ i ∧ Odd (h/2^v) ∧ h=2^v*(h/2^v) := by
  let test := fun u : ℕ => decide (h=2^u*(h/2^u) ∧ (h/2^u)%2=1)
  obtain ⟨u,within,d,⟨k,odd⟩,split⟩ := existsOdd
  have div : h / 2^u=d := by rw [split,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (2:ℤ)≠0))]
  have good : test u=true := decide_eq_true (by rw [div]; exact ⟨split,by omega⟩)
  have candidate : u∈List.range (i+1) := List.mem_range.mpr (by omega)
  change ((List.range (i+1)).find? test).getD 0 ≤ i ∧ _
  cases found : (List.range (i+1)).find? test with
  | none => exact False.elim ((List.find?_eq_none.mp found) u candidate good)
  | some v =>
    have hv := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have both := of_decide_eq_true (show test v=true from List.find?_some found)
    have selected : Ssc.D1.oddOrder i h=v := by unfold Ssc.D1.oddOrder; change ((List.range (i+1)).find? test).getD 0=v; rw [found]; rfl
    refine ⟨by simp; omega,?_,?_⟩
    · rw [selected]
      exact ⟨(h/2^v)/2,by omega⟩
    · rw [selected]
      exact both.1
