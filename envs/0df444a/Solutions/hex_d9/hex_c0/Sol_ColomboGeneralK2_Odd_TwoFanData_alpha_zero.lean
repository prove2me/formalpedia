-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.alpha_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:43:17.110651+00:00
-- url     : https://prove2.me/submissions/4ed2d6f0-dd8a-4d8c-8769-68f7e8c62ac7

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
namespace TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) :
    D.alpha ⟨0, by have hm := D.hm; omega⟩ =
      ⟨0, by have hm := D.hm; omega⟩ := by
  apply Fin.ext
  change (D.alpha ⟨0, by have hm := D.hm; omega⟩ : Nat) = 0
  by_contra hzero
  have hpos : 0 < (D.alpha ⟨0, by have hm := D.hm; omega⟩ : Nat) :=
    Nat.pos_of_ne_zero hzero
  let p : Fin (2 * m) := ⟨(D.alpha ⟨0, by have hm := D.hm; omega⟩ : Nat) - 1,
    by have ha := (D.alpha ⟨0, by have hm := D.hm; omega⟩).isLt; omega⟩
  obtain ⟨q, hq⟩ := D.merge.rank.surjective p
  rcases q with q | q
  · have hq0 : (⟨0, by have hm := D.hm; omega⟩ : Fin m) ≤ q := by
      change 0 ≤ (q : Nat)
      omega
    have hle := D.merge.left_strict.monotone hq0
    have hlt : D.merge.rank (Sum.inl q) <
        D.alpha ⟨0, by have hm := D.hm; omega⟩ := by
      rw [hq]
      change (p : Nat) < _
      simp only [p]
      omega
    exact (not_lt_of_ge hle) hlt
  · have hq0 : (⟨0, by have hm := D.hm; omega⟩ : Fin m) ≤ q := by
      change 0 ≤ (q : Nat)
      omega
    have hright := D.merge.right_strict.monotone hq0
    have hpair := D.merge.paired ⟨0, by have hm := D.hm; omega⟩
    have hleftRight : D.alpha ⟨0, by have hm := D.hm; omega⟩ <
        D.merge.rank (Sum.inr q) :=
      lt_of_lt_of_le hpair hright
    have hlt : D.merge.rank (Sum.inr q) <
        D.alpha ⟨0, by have hm := D.hm; omega⟩ := by
      rw [hq]
      change (p : Nat) < _
      simp only [p]
      omega
    exact (not_lt_of_ge hleftRight.le) hlt
end TwoFanData
end ColomboGeneralK2.Odd
