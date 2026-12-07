-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LCDer.norm_Rq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:26.371706+00:00
-- url     : https://prove2.me/submissions/6599d7b9-a38f-47f2-bd15-30e97d2a0fba

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Definitions.hex_05.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondFubini
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugate
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivative
import Theorems.hex_f9.hex_4c.Thm_GlobalTheory_CompanionTheory_LCDer_Rq_apply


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
theorem _root_.solution {M : complexMatrix3} {b : ℝ} (hb1 : 1 ≤ b) (hb : ‖Rm M‖ ≤ b) (X : E5) : ‖Rq M X‖ ≤ b * ‖X‖ := by
  have h0 : 0 ≤ b := by linarith
  rw [Rq_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖Rm M X.1‖ ≤ ‖Rm M‖ * ‖X.1‖ := (Rm M).le_opNorm _
      _ ≤ b * ‖X‖ := by
        gcongr
        exact norm_fst_le X
  · calc ‖X.2‖ ≤ ‖X‖ := norm_snd_le X
      _ ≤ b * ‖X‖ := le_mul_of_one_le_left (norm_nonneg _) hb1
end GlobalTheory.CompanionTheory.LCDer
