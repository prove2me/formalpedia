-- Prove2me | solution 1 for NRR.TopBottomSeparator.fiber_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:47.555796+00:00
-- url     : https://prove2.me/submissions/d3b3d54f-fe6e-4039-b5a4-71c74137b2c8

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Theorems.hex_62.hex_83.Thm_NRR_TopBottomSeparator_exists_mem_fiber

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    {y : SignedInterval | (x, y) ∈ S.carrier}.Nonempty := by
  obtain ⟨y, hy⟩ := S.exists_mem_fiber x
  exact ⟨y, hy⟩
end NRR.TopBottomSeparator
