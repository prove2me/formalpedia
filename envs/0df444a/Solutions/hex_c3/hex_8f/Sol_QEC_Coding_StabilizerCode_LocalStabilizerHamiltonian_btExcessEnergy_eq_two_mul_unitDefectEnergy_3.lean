-- Prove2me | solution 3 for QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.btExcessEnergy_eq_two_mul_unitDefectEnergy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:46.172028+00:00
-- url     : https://prove2.me/submissions/3a990845-0075-44e2-a4dd-82099e2bd381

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold H.btExcessEnergy; try unfold H.unitDefectEnergy; first | rfl | ring | abel | norm_num | simp_all | grind)
