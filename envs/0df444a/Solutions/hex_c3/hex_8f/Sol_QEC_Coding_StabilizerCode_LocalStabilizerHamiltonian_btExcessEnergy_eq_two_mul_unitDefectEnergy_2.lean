-- Prove2me | solution 2 for QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_eq_two_mul_unitDefectEnergy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:12:56.800714+00:00
-- url     : https://prove2.me/submissions/8613b176-c933-4b38-86a7-2b7249087568

import Definitions.hex_84.hex_11.Def_QEC_Coding_Stabilizer_ErrorPath
import Definitions.hex_6e.hex_d5.Def_QEC_Coding_Stabilizer_Energy
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.StabilizerCode
open QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian
open PauliSymplectic
open scoped Classical
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ]
theorem solution
    (H : LocalStabilizerHamiltonian (ι := ι) (κ := κ))
    (E : Binary ι) :
    H.btExcessEnergy E = 2 * H.unitDefectEnergy E := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
