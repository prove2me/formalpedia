-- Prove2me | solution 2 for NewtonianLipschitz.candidateMaximum_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:07.220959+00:00
-- url     : https://prove2.me/submissions/3853119c-8710-478f-98bd-a3503c54e4a4

module
public import Definitions.hex_1a.hex_f9.Def_NewtonianLipschitz_CubicCandidate
public import Definitions.hex_37.hex_ab.Def_NewtonianLipschitz_ScalarMaximum
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution :
    candidateMaximum = candidateCoefficient candidateCriticalPoint := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
