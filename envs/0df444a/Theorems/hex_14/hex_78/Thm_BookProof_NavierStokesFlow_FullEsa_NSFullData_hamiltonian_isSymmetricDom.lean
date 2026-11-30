-- Prove2me | Theorems.hex_14.hex_78.Thm_BookProof_NavierStokesFlow_FullEsa_NSFullData_hamiltonian_isSymmetricDom
-- name    : BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:19:04.543009+00:00
-- url     : https://prove2.me/theorems/1478a798-5a9f-4cc1-b50f-5f1fde9ddb3e
-- title:
--   `BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom` : IsSymmetricDom d.hamiltonian
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFullEsa`.
--
--   `BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom` : IsSymmetricDom d.hamiltonian
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom`.

-- Generated from ChapterNavierStokesFullEsa.lean — theorem BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom
import Mathlib
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_2c.hex_26.Def_ChapterNavierStokesCanonicalVector
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow.CanonicalVector
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FullEsa


open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
variable (d : NSFullData F)

theorem BookProof.NavierStokesFlow.FullEsa.NSFullData.hamiltonian_isSymmetricDom : IsSymmetricDom d.hamiltonian := by sorry
