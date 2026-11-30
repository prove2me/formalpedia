-- Prove2me | Theorems.hex_2a.hex_a3.Thm_BookProof_SmHamiltonian_wall_sq
-- name    : BookProof.SmHamiltonian.wall_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T20:09:30.516909+00:00
-- url     : https://prove2.me/theorems/2aa3ba9b-1253-4632-a835-379608fde299
-- title:
--   `BookProof.SmHamiltonian.wall_sq` (P : SmParams) (q : ℝ) : 1 / 2 * (Real.sqrt (P.lam / 2) * (q - P.vev ^ 2)) ^ 2 = P.lam / 4 * (q - P.vev ^ 2) ^ 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.wall_sq` (P : SmParams) (q : ℝ) : 1 / 2 * (Real.sqrt (P.lam / 2) * (q - P.vev ^ 2)) ^ 2 = P.lam / 4 * (q - P.vev ^ 2) ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.wall_sq`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.wall_sq
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.wall_sq (P : SmParams) (q : ℝ) :
    1 / 2 * (Real.sqrt (P.lam / 2) * (q - P.vev ^ 2)) ^ 2
      = P.lam / 4 * (q - P.vev ^ 2) ^ 2 := by sorry
