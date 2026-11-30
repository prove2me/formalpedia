-- Prove2me | Theorems.hex_32.hex_6f.Thm_BookProof_NavierStokesFlow_matrixFlow_commute_of_commute
-- name    : BookProof.NavierStokesFlow.matrixFlow_commute_of_commute
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:38:20.472972+00:00
-- url     : https://prove2.me/theorems/326f579e-7af4-40f8-846d-95c52ad597fe
-- title:
--   `BookProof.NavierStokesFlow.matrixFlow_commute_of_commute` (t : ℝ) : nsFlowUnitary d t * nsHamiltonian d = nsHamiltonian d * nsFlowUnitary d t
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesCauchy`.
--
--   `BookProof.NavierStokesFlow.matrixFlow_commute_of_commute` (t : ℝ) : nsFlowUnitary d t * nsHamiltonian d = nsHamiltonian d * nsFlowUnitary d t
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.matrixFlow_commute_of_commute`.

-- Generated from ChapterNavierStokesCauchy.lean — theorem BookProof.NavierStokesFlow.matrixFlow_commute_of_commute
import Mathlib
import Definitions.hex_19.hex_bb.Def_ChapterNavierStokesCauchy
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow


open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : ℕ}
variable {n : ℕ} (d : NSTruncation n)

theorem BookProof.NavierStokesFlow.matrixFlow_commute_of_commute (t : ℝ) :
    nsFlowUnitary d t * nsHamiltonian d = nsHamiltonian d * nsFlowUnitary d t := by sorry
