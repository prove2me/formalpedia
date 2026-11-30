-- Prove2me | solution 1 for P2M_noncompact_iio__504c49bd13f2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:37.073245+00:00
-- url     : https://prove2.me/submissions/c64a47bd-f141-4c4b-9564-8d656e1ba08b

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
import Theorems.hex_2b.hex_ea.Thm_clopen_in_r
import Theorems.hex_d4.hex_74.Thm_noncompact_nnreal

set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]
theorem _root_.solution (x : NNReal) (hx : 0 < x) : NoncompactSpace (Set.Iio x) := by
  let s := Set.Iio x
  have h : ¬ CompactSpace s := by
    by_contra h'
    have hc : IsCompact s := by exact isCompact_iff_compactSpace.mpr h'
    have hs : IsClosed s := by exact IsCompact.isClosed hc
    have ho : IsOpen s := by exact isOpen_Iio
    have hn : Nonempty s := by
      apply nonempty_subtype.mpr
      exact Exists.intro 0 hx
    have hc' := clopen_in_r s
    apply hc'
    constructor
    · exact Set.nonempty_iff_ne_empty'.mp hn
    · by_contra ha
      rw [ha] at h'
      have : ¬ IsCompact (Set.univ : Set NNReal) := by
        have ht : ¬ CompactSpace (NNReal) := by
          exact not_compactSpace_iff.mpr noncompact_nnreal
        by_contra ht'
        apply ht
        exact { isCompact_univ := ht' }
      apply this
      exact isCompact_iff_compactSpace.mpr h'
    exact ⟨ hs, ho ⟩
  exact not_compactSpace_iff.mp h
