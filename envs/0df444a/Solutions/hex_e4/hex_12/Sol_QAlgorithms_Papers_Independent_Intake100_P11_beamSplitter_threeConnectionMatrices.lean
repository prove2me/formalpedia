-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.beamSplitter_threeConnectionMatrices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:48:46.37848+00:00
-- url     : https://prove2.me/submissions/0e52054d-4a2c-43f4-9893-d371f13367ac

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
import Theorems.hex_6c.hex_d4.Thm_QAlgorithms_Papers_Independent_Intake100_P11_connectionGate_quadraticAlgebra
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF p.9, Eqs.(17)--(19): SUPPORTING cube identity and nine-ancilla count
for three source modules, including both intensity-reflectivity endpoints.
The all-normal-state operational node is deferred; a matrix is not a channel. -/
theorem solution
    (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    let settings := beamSettings R
    let program := List.replicate 3 settings
    phaseFreeBeamMatrix R * phaseFreeBeamMatrix R = 1 ∧
    connectionMatrix settings.kappa1 settings.kappa2 settings.eta ^ 3 =
      beamSplitterGrouped R ∧
    connectionWord program = beamSplitterGrouped R ∧
    connectionAncillas program = 9 := by
  let B := phaseFreeBeamMatrix R
  let s := beamSettings R
  let C := connectionMatrix s.kappa1 s.kappa2 s.eta
  have hB : B * B = 1 := by
    have ha := Real.sq_sqrt hR0
    have hb := Real.sq_sqrt (sub_nonneg.mpr hR1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, phaseFreeBeamMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  have hK : connectionQuadratic s.kappa1 s.kappa2 s.eta = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, B, beamSettings, phaseFreeBeamMatrix, connectionQuadratic]
  have hC : C = Matrix.fromBlocks (-B) (-1 : Mat2) 1 0 := by
    rw [show C = _ from (connectionGate_quadraticAlgebra.1 s.kappa1 s.kappa2 s.eta).1, hK]
  have h3 : C ^ 3 = beamSplitterGrouped R := by
    change C ^ 3 = Matrix.fromBlocks B 0 0 B
    simp [hC, pow_succ, Matrix.fromBlocks_multiply, hB]
  refine ⟨hB, h3, ?_, rfl⟩
  change C * (C * (C * 1)) = beamSplitterGrouped R
  simpa [pow_succ, mul_assoc] using h3
