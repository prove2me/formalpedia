-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.J_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:19.047693+00:00
-- url     : https://prove2.me/submissions/491ff020-fdf7-47ab-94a7-637673039004

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_06.hex_c5.Thm_GlobalTheory_CompanionTheory_LCDer_inn_eq_J
import Theorems.hex_57.hex_c6.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_inn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology LineDeriv
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer
namespace GlobalTheory.CompanionTheory.LCDer
theorem _root_.solution (Q : Sw) {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) :
    AEStronglyMeasurable (fun p : M22 × ℂ => J Q M p.1 p.2) volume := by
  have e : (fun p : M22 × ℂ => J Q M p.1 p.2) = fun p : M22 × ℂ => inn Q (gl M hM) (Matrix.of p.1) p.2 := by
    funext p
    rw [inn_eq_J]
  rw [e]
  exact (GlobalTheory.CompanionTheory.SecJC.measurable_inn Q (gl M hM)).aestronglyMeasurable
end GlobalTheory.CompanionTheory.LCDer
