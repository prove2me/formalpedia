-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepared_window_disjoint_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:22:49.727606+00:00
-- url     : https://prove2.me/submissions/9242355a-3237-4579-900c-3f2e11dcad14

import Definitions.hex_16.hex_0c.Def_DynApproxIdx_Main_NativePreparedWindowDisjointSeparation

open DynApproxIdx.Main NativePreparedWindowDisjointSeparation NativeRunBoundaries DualPatchFringes

theorem solution : NativePreparedWindowDisjointSeparation.Spec := by
  intro oldMid newMid oldCount newCount lower upper holdMid hnewMid hlower hupper hdisjoint
  by_cases horder : oldMid ≤ newMid
  · by_cases hfirst : oldMid + 3 * oldCount + 3 * upper.toList.length ≤
        newMid - 3 * lower.toList.length
    · exact Or.inl hfirst
    · let z := newMid - 3
      have hLowerBound : newMid - 3 ≤ newMid - 3 * lower.toList.length := by omega
      have hOldStart : oldMid - 3 ≤ z := by dsimp [z]; omega
      have hOldEnd : z < oldMid + 3 * oldCount + 3 := by
        have hlt := Nat.lt_of_not_ge hfirst
        dsimp [z]
        omega
      have hNewStart : newMid - 3 ≤ z := by simp [z]
      have hNewEnd : z < newMid + 3 * newCount + 3 := by
        dsimp [z]
        omega
      exact False.elim (hdisjoint z ⟨hOldStart, hOldEnd⟩ ⟨hNewStart, hNewEnd⟩)
  · by_cases hsecond : newMid + 3 * newCount + 3 * upper.toList.length ≤
        oldMid - 3 * lower.toList.length
    · exact Or.inr hsecond
    · let z := oldMid - 3
      have hLowerBound : oldMid - 3 ≤ oldMid - 3 * lower.toList.length := by omega
      have hNewStart : newMid - 3 ≤ z := by dsimp [z]; omega
      have hNewEnd : z < newMid + 3 * newCount + 3 := by
        have hlt := Nat.lt_of_not_ge hsecond
        dsimp [z]
        omega
      have hOldStart : oldMid - 3 ≤ z := by simp [z]
      have hOldEnd : z < oldMid + 3 * oldCount + 3 := by dsimp [z]; omega
      exact False.elim (hdisjoint z ⟨hOldStart, hOldEnd⟩ ⟨hNewStart, hNewEnd⟩)
