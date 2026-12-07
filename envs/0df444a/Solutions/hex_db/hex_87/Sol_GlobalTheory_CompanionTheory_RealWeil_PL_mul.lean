-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealWeil.PL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:23:09.778439+00:00
-- url     : https://prove2.me/submissions/b217c8aa-dd21-4ee2-bb35-16c51d4b75fb

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_bb.hex_8b.Thm_GlobalTheory_CompanionTheory_RealWeil_mem_m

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
theorem _root_.solution {g g' : Matrix (Fin 2) (Fin 2) ℝ} (hg : PL g) (hg' : PL g') (hd : g'.det = 1) : PL (g * g') := by
  intro h hh Φ hΦ
  rw [Matrix.mul_assoc, hg _ (by rw [Matrix.det_mul, hd, hh, one_mul]) Φ hΦ, hg' h hh Φ hΦ, hg g' hd _ (mem_m hh hΦ)]
end GlobalTheory.CompanionTheory.RealWeil
