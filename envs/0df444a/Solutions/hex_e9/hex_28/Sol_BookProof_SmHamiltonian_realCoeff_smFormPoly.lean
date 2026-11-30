-- Prove2me | solution 1 for BookProof.SmHamiltonian.realCoeff_smFormPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T10:19:15.267631+00:00
-- url     : https://prove2.me/submissions/7cad37d4-157d-497c-9a35-1449c1543f2b

-- Generated from ChapterSmHamiltonian.lean — solution of BookProof.SmHamiltonian.realCoeff_smFormPoly
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Theorems.hex_4f.hex_32.Thm_BookProof_SmHamiltonian_realCoeff_smMagG
import Theorems.hex_28.hex_cf.Thm_BookProof_SmHamiltonian_realCoeff_smMagW
import Theorems.hex_0e.hex_b5.Thm_BookProof_SmHamiltonian_realCoeff_smMagB
import Theorems.hex_32.hex_ab.Thm_BookProof_SmHamiltonian_realCoeff_smCovD
import Theorems.hex_f7.hex_f5.Thm_BookProof_SmHamiltonian_realCoeff_smWall
import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.SmHamiltonian




open MvPolynomial
open BookProof.SmOneParticle
open BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.HermiteProductCore BookProof.FarisLavine
open BookProof.FriedrichsExtension

noncomputable section

variable {D : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (P : SmParams) (co : Fin 163 → Fin D) (r : SmForm) :
    RealCoeff (smFormPoly P co r) := by

  rcases r with ⟨a, i⟩ | ⟨k, i⟩ | i | ⟨a, i⟩ | u
  · exact realCoeff_smMagG P co a i
  · exact realCoeff_smMagW P co k i
  · exact realCoeff_smMagB co i
  · exact realCoeff_smCovD P co a i
  · exact realCoeff_smWall P co
