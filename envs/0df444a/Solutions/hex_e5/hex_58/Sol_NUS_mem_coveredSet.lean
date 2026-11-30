-- Prove2me | solution 1 for NUS.mem_coveredSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:00:57.818426+00:00
-- url     : https://prove2.me/submissions/f22893ea-9f05-4a43-863d-afed68f3e066

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_32.hex_fb.Thm_NUS_mem_offSide

set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace NUS
theorem _root_.solution {R : Finset (Configuration V)} {σ ω : V → Bool} {v : V} :
    v ∈ coveredSet R σ ω ↔ σ v = false ∧ ∃ u ∈ covSet R v, ω u = true := by
  unfold coveredSet
  rw [Finset.mem_filter, mem_offSide]
end NUS
