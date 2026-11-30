-- Prove2me | solution 2 for BookProof.SmHamiltonian.sm_friedrichs_extension
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-24T12:13:21.978847+00:00
-- url     : https://prove2.me/submissions/196e720f-780c-4ffc-a42d-44c8590f1d37

import Definitions.hex_0f.hex_b1.Def_ChapterSmOneParticle
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Mathlib
import Definitions.hex_90.hex_11.Def_ChapterSmHamiltonian
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Theorems.hex_5b.hex_75.Thm_BookProof_FriedrichsCanonical_friedrichsOp_isPositiveSelfAdjointExtension
import Theorems.hex_09.hex_ef.Thm_BookProof_SmHamiltonian_smHamiltonian_symmetricOn
import Theorems.hex_7e.hex_ac.Thm_BookProof_SmHamiltonian_smHamiltonian_quadForm_nonneg
-- Generated from ChapterSmHamiltonian.lean — theorem solution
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
theorem solution (P : SmParams) :
    ∃ (Dom : Submodule ℂ (L2d 163)) (A : Dom →ₗ[ℂ] L2d 163),
      IsPositiveSelfAdjointExtension (smHamiltonian P) A := by
  let Q : BookProof.FriedrichsExtension.PosSymOp (L2d 163) :=
    { dom := BookProof.HermiteProductCore.polyGaussCore (d := 163)
      op := smHamiltonian P
      sym := smHamiltonian_symmetricOn P
      pos := fun x => smHamiltonian_quadForm_nonneg P x }
  exact ⟨_, _, BookProof.FriedrichsCanonical.friedrichsOp_isPositiveSelfAdjointExtension Q
    BookProof.HermiteProductCore.polyGaussCore_dense⟩
