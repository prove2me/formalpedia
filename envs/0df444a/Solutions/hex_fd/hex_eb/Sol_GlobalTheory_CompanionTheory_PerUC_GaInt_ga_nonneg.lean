-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GaInt.ga_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:36.787419+00:00
-- url     : https://prove2.me/submissions/f4350018-00c6-4e90-a4e8-212fc454148a

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTop
import Theorems.hex_d2.hex_a9.Thm_GlobalTheory_CompanionTheory_MajGm_kern_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GaInt
namespace GlobalTheory.CompanionTheory.PerUC.GaInt
theorem _root_.solution (σ : ℝ) (m : ℕ) (h : M22) : 0 ≤ GlobalTheory.CompanionTheory.PerUC.ga σ m h := by
  unfold GlobalTheory.CompanionTheory.PerUC.ga
  split_ifs with hc
  · have hr : 0 < ‖h 0 0‖ := norm_pos_iff.mpr hc.2
    have := GlobalTheory.CompanionTheory.MajGm.kern_nonneg (1 - σ) ‖h 0 0‖ hr (h 1 1 - h 1 0 / h 0 0 * h 0 1)
    have h0 := Real.rpow_nonneg hr.le (-2 - 2 * σ)
    positivity
  · exact le_rfl
end GlobalTheory.CompanionTheory.PerUC.GaInt
