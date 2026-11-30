-- Prove2me | solution 1 for BookProof.ChapterCPTHamiltonian.MassA_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T22:56:42.411578+00:00
-- url     : https://prove2.me/submissions/272c0971-21a9-4e45-9da5-565d61d547da

-- Generated from ChapterCPTHamiltonian.lean — solution of BookProof.ChapterCPTHamiltonian.MassA_conjTranspose
import Mathlib
import Definitions.hex_b9.hex_b6.Def_ChapterCPTHamiltonian
import Theorems.hex_81.hex_f7.Thm_BookProof_ChapterCPTHamiltonian_MassAZ_transpose
import Theorems.hex_ef.hex_d6.Thm_BookProof_ChapterCPTHamiltonian_castMat_conjTranspose
import Theorems.hex_68.hex_00.Thm_BookProof_ChapterCPTHamiltonian_MassA_eq_cast
open BookProof.ChapterCPTHamiltonian



open Matrix


open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution : (MassA)ᴴ = -MassA := by

  rw [MassA_eq_cast, castMat_conjTranspose, MassAZ_transpose, map_neg]
