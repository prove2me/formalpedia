-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:12.76362+00:00
-- url     : https://prove2.me/submissions/a285056e-844c-4c2d-a493-89088165e2e2

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_a9.hex_0e.Thm_GlobalTheory_CompanionTheory_RealWeil_rWR_zero
import Theorems.hex_ae.hex_7b.Thm_GlobalTheory_CompanionTheory_RealWeil_sgR_mul_abs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution {a : ℝ} (ha : a ≠ 0) (b d : ℝ) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR a b 0 d Φ z = ee (a * b * Complex.normSq z) * (a : ℂ) * Φ ((a : ℂ) * z) := by
  rw [rWR_zero, mul_assoc (ee _), sgR_mul_abs ha]
end GlobalTheory.CompanionTheory.RealWeil
