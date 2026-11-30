-- Prove2me | solution 1 for LatinQuarter.cyclic_scs_eq_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:27:49.27191+00:00
-- url     : https://prove2.me/submissions/39204d0c-eb73-4b8b-9c9f-b96fcc13d198

module
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Definitions.hex_d4.hex_f5.Def_LeanPool_LatinQuarter_LowerBound
public import Definitions.hex_34.hex_06.Def_LeanPool_LatinQuarter_CornerSize
public import Definitions.hex_d8.hex_3f.Def_LeanPool_LatinQuarter_Main
public import Theorems.hex_c4.hex_e7.Thm_LatinQuarter_critical_set_lower_bound
public import Theorems.hex_14.hex_25.Thm_LatinQuarter_cornerSet_card
public import Theorems.hex_9b.hex_4d.Thm_LatinQuarter_cornerSet_isCritical

set_option autoImplicit true
@[expose] public section
public section
open LatinQuarter
namespace LatinQuarter
theorem _root_.solution (n : ℕ) (hn : 0 < n) :
    scsOf (cyclic n) = n * n / 4 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨cornerSet n, cornerSet_isCritical n hn, cornerSet_card n hn⟩
  · rintro m ⟨P, hP, rfl⟩
    exact critical_set_lower_bound P (cyclic n) hP
end LatinQuarter
