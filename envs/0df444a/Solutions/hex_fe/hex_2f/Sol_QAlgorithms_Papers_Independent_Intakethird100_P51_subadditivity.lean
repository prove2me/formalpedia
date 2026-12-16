-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.subadditivity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:12:39.180658+00:00
-- url     : https://prove2.me/submissions/65bc5c6f-d5b1-46b7-9401-f64526a033ea

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_90.hex_a3.Thm_QAlgorithms_Papers_Independent_Next46_P23_entropy_properties
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

open QAlgorithms.Papers.Independent.Next46.P23 (entropy_properties)

theorem solution {A B : Type}
    [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (rho : Mat (A × B)) (h : FaithfulDensity rho) :
    entropy rho ≤ entropy (traceRight rho) + entropy (traceLeft rho) ∧
      (entropy rho = entropy (traceRight rho) + entropy (traceLeft rho) ↔
        rho = Matrix.kronecker (traceRight rho) (traceLeft rho)) := by
  have hr : IsDensityMatrix rho := ⟨h.1.posSemidef, h.2⟩
  exact (entropy_properties (I := A)).2.2.2.2 A B rho hr

end
