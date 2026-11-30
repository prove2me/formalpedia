-- Prove2me | solution 1 for RealIntervals.BoundedInterval_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:38.809661+00:00
-- url     : https://prove2.me/submissions/a5748bcb-4f3f-4448-8155-af1bfe07a892

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : BoundedInterval_as_set I ⊆ Icc I.left_endpoint I.right_endpoint := by
  have ⟨a, b, lt, kind⟩ := I
  match kind with
  | IooKind => exact Ioo_subset_Icc_self
  | IocKind => exact Ioc_subset_Icc_self
  | IcoKind => exact Ico_subset_Icc_self
  | IccKind => exact Eq.subset rfl
end RealIntervals
