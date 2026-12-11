-- Prove2me | solution 1 for SLkWildCore.sl3_v3_p7_witness_valid
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:18:51.578232+00:00
-- url     : https://prove2.me/submissions/776b3159-b275-44d4-ac3e-075c68a35f6d

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : checkV3_7 = true := by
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
