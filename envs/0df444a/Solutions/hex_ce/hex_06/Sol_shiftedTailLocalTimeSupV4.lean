-- Prove2me | solution 1 for shiftedTailLocalTimeSupV4
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T22:05:11.611722+00:00
-- url     : https://prove2.me/submissions/f2f11b25-2a1c-4985-9b0c-809b3b4ce9c9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Kyprianou.Ch06 Set
open scoped NNReal
set_option autoImplicit false
set_option linter.unusedVariables false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal) (s T : NNReal) (w : Omega)
    (hMonotone : Monotone (fun t : NNReal => L t w))
    (hSurvives : (s : WithTop NNReal) < totalLocalTimeV2 L w)
    (hAtLevel : L T w = s)
    (hBefore : ∀ t : NNReal, t < T → L t w ≤ s) :
    totalLocalTimeV2 (fun u (_ : Unit) => L (T + u) w - L T w) () =
      (if totalLocalTimeV2 L w = ⊤ then ⊤ else
        (((totalLocalTimeV2 L w).untopD 0 - s : NNReal) : WithTop NNReal)) := by
  let a : WithTop NNReal := totalLocalTimeV2 L w
  let b : WithTop NNReal := totalLocalTimeV2 (fun u (_ : Unit) => L (T+u) w-L T w) ()
  have ha (u : NNReal) : ((L u w : NNReal) : WithTop NNReal) ≤ a := le_iSup (fun t => (L t w : WithTop NNReal)) u
  have hb (u : NNReal) : ((L (T+u) w-s : NNReal) : WithTop NNReal) ≤ b := by
    rw [← hAtLevel]
    exact le_iSup (fun t => ((L (T+t) w - L T w : NNReal) : WithTop NNReal)) u
  have hBound (B : NNReal) (hB : b ≤ (B : WithTop NNReal)) :
      a ≤ ((B+s : NNReal) : WithTop NNReal) := by
    apply iSup_le
    intro u
    apply WithTop.coe_le_coe.mpr
    by_cases hu : u < T
    · exact (hBefore u hu).trans (le_add_left le_rfl)
    · have he : T + (u-T) = u := by rw [add_comm,tsub_add_cancel_of_le (le_of_not_gt hu)]
      have hle := WithTop.coe_le_coe.mp ((hb (u-T)).trans hB)
      rw [he] at hle
      exact tsub_le_iff_right.mp hle
  change b = (if a = ⊤ then ⊤ else (((a.untopD 0-s : NNReal)) : WithTop NNReal))
  by_cases ht : a = ⊤
  · rw [if_pos ht]
    by_contra! hne
    obtain ⟨B,hB⟩ := WithTop.ne_top_iff_exists.mp hne
    have hh := hBound B hB.ge
    rw [ht] at hh
    exact WithTop.coe_ne_top (top_unique hh)
  · rw [if_neg ht]
    obtain ⟨A,hA⟩ := WithTop.ne_top_iff_exists.mp ht
    have hs : s ≤ A := by
      apply le_of_lt
      exact WithTop.coe_lt_coe.mp (hA ▸ hSurvives)
    have hU : b ≤ ((A-s : NNReal) : WithTop NNReal) := by
      apply iSup_le
      intro u
      apply WithTop.coe_le_coe.mpr
      rw [hAtLevel]
      have h := WithTop.coe_le_coe.mp (hA ▸ ha (T+u))
      exact tsub_le_tsub_right h _
    rw [← hA, WithTop.untopD_coe]
    apply le_antisymm hU
    obtain ⟨B,hB⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hU)
    have h := WithTop.coe_le_coe.mp (hA ▸ hBound B hB.ge)
    rw [← hB]
    exact WithTop.coe_le_coe.mpr (tsub_le_iff_right.mpr h)
