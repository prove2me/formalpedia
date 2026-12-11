-- Prove2me | solution 1 for SLkWildCore.v20_pure_even_sl2_valid_and_wild
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:19:59.462073+00:00
-- url     : https://prove2.me/submissions/2f1e2c76-522f-4fb5-a9e7-66dea4cea961

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : checkV20 = true := by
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
