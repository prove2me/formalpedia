-- Prove2me | solution 1 for SLkWildCore.sl4_v4_p9_witness_valid
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:23:38.331863+00:00
-- url     : https://prove2.me/submissions/d4e52f5b-5c08-4ff3-8195-55901338ccc2

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : checkV4_9 = true := by
  first
    | decide
    | rfl
    | (intros; omega)
    | (simp only []; omega)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (intro r; simp only []; omega)
    | decide +kernel
    | (unfold det2 det3; grind)
    | (unfold det2; grind)
    | (unfold det3 det2; grind)
    | (intros; unfold det2 at *; grind)
    | (rcases hs with rfl | rfl <;> unfold det2 <;> (rw [Int.emod_emod_of_dvd] <;> grind))
    | grind
    | (intros; grind)
