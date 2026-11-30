-- Prove2me | Theorems.hex_14.hex_01.Thm_OpenProblems_QEDM005_claim
-- name    : OpenProblems.QEDM005.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T07:31:45.223485+00:00
-- url     : https://prove2.me/theorems/14014beb-5c4d-4997-bd4b-8e44173a7720
-- title:
--   Smallest dimension of a cubic-homogeneous Jacobian counterexample
-- statement:
--   Let N_3 be the least n such that there is H=(H_1,...,H_n), each H_i in C[x_1..x_n] homogeneous of degree 3, with JH nilpotent and x+H not an automorphism of C^n. Hubbers (n<=4) gives N_3>=5; de Bondt (arXiv:2610.24889, unrefereed) gives N_3<=18. Determine N_3; in particular decide whether the Jacobian conjecture holds for cubic homogeneous maps in dimension 5. Board target (the Lean Claim): dimension 5, i.e. prove that every such $x+H$ in dimension 5 is an automorphism (so $N_3>5$); the exact value of $N_3$ is a further question.
-- source:
--   QED open problem QED-M005, https://floration.github.io/QED/#QED-M005

import Mathlib
import Definitions.hex_4b.hex_da.Def_QED_M005

namespace OpenProblems.QEDM005
theorem claim : Claim := by sorry
end OpenProblems.QEDM005
