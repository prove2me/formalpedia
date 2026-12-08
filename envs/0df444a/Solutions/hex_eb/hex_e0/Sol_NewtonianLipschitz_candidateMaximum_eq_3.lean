-- Prove2me | solution 3 for NewtonianLipschitz.candidateMaximum_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:34:57.675307+00:00
-- url     : https://prove2.me/submissions/af93b321-b81b-4f1c-961f-a71962d1f292

module
public import Definitions.hex_1a.hex_f9.Def_NewtonianLipschitz_CubicCandidate
public import Definitions.hex_37.hex_ab.Def_NewtonianLipschitz_ScalarMaximum
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution :
    candidateMaximum = candidateCoefficient candidateCriticalPoint := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold candidateMaximum; try unfold candidateCoefficient; try unfold candidateCriticalPoint; first | rfl | ring | abel | norm_num | simp_all | grind)
