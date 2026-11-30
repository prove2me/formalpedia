-- Prove2me | solution 1 for RealIntervals.Real.exists_isGLB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:42.533152+00:00
-- url     : https://prove2.me/submissions/3140e1ba-6a2d-4080-9ef9-5ab76ee2ba76

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
namespace Real
theorem _root_.solution {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S)
    : ∃ x, IsGLB S x := by
  use sInf S
  rw [Real.sInf_def, ← isLUB_neg, Real.sSup_def, dif_pos]
  . apply Classical.choose_spec
  exact ⟨nonempty_neg.mpr hne, BddBelow.neg hbdd⟩
end Real
end RealIntervals
