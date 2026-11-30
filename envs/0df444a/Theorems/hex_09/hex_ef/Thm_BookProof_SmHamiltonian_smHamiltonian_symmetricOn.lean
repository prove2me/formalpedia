-- Prove2me | Theorems.hex_09.hex_ef.Thm_BookProof_SmHamiltonian_smHamiltonian_symmetricOn
-- name    : BookProof.SmHamiltonian.smHamiltonian_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T23:15:47.578153+00:00
-- url     : https://prove2.me/theorems/09efdc79-fb80-44b7-af82-fa85bd12f61e
-- title:
--   `BookProof.SmHamiltonian.smHamiltonian_symmetricOn` (P : SmParams) : SymmetricOn (polyGaussCore (d := 163)) (smHamiltonian P)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmHamiltonian`.
--
--   `BookProof.SmHamiltonian.smHamiltonian_symmetricOn` (P : SmParams) : SymmetricOn (polyGaussCore (d := 163)) (smHamiltonian P)
--
--   Formalization note: Lean 4 identifier `BookProof.SmHamiltonian.smHamiltonian_symmetricOn`.

-- Generated from ChapterSmHamiltonian.lean — theorem BookProof.SmHamiltonian.smHamiltonian_symmetricOn
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs
open BookProof.SmHamiltonian



open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

theorem BookProof.SmHamiltonian.smHamiltonian_symmetricOn (P : SmParams) :
    SymmetricOn (polyGaussCore (d := 163)) (smHamiltonian P) := by sorry
