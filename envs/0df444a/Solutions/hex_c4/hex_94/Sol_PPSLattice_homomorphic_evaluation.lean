-- Prove2me | solution 1 for PPSLattice.homomorphic_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:27:38.984651+00:00
-- url     : https://prove2.me/submissions/7369b26f-5b5d-42ec-9602-e2956ecc4d91

import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Theorems.hex_3b.hex_ee.Thm_PPSLattice_homEvalNand_efficient
import Theorems.hex_bb.hex_04.Thm_PPSLattice_homEvalNand_valid

set_option autoImplicit false

open PPSLattice

theorem solution : ∃ H : HomEval, ∃ c : ℕ, H.Efficient ∧ H.Valid c := by
  exact ⟨homEvalNand, 2, homEvalNand_efficient, homEvalNand_valid⟩
