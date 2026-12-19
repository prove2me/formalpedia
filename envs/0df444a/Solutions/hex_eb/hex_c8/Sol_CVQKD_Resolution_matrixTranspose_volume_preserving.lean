-- Prove2me | solution 1 for CVQKD.Resolution.matrixTranspose_volume_preserving
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:22.669428+00:00
-- url     : https://prove2.me/submissions/e4c2d564-a379-44dc-ae05-d41134993c29

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution :
    MeasurePreserving (fun A : ParameterMatrix => Aᵀ) := by
  let e := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℂ
  have he : e.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    ext A i j
    rfl
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hne : e.toLinearMap.det ≠ 0 := by intro h; simp [h] at hd
  have ha : |e.toLinearMap.det| = 1 := by
    have hs : |e.toLinearMap.det|^2 = 1 := by rw [sq_abs, pow_two, hd]
    nlinarith [abs_nonneg e.toLinearMap.det]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure ParameterMatrix) hne
  rw [abs_inv, ha, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  exact ⟨continuous_id.matrix_transpose.measurable, hmap⟩
