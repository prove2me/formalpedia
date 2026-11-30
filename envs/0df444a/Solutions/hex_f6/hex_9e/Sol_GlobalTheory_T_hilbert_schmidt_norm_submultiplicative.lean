-- Prove2me | solution 1 for GlobalTheory.T.hilbert_schmidt_norm_submultiplicative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:43.201458+00:00
-- url     : https://prove2.me/submissions/6c0b0346-d2f5-4efa-a5f5-8b437bf7b8c7

import Mathlib
import Definitions.hex_6b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicative
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_82.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicativeStatement
import Theorems.hex_78.hex_d8.Thm_GlobalTheory_CompanionTheory_RgHe_hs_mul_le_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ), Formalism.REAL.hs (P * Q) ≤ Formalism.REAL.hs P * Formalism.REAL.hs Q := by
  first | exact @GlobalTheory.CompanionTheory.RgHe.hs_mul_le_mul | exact GlobalTheory.CompanionTheory.RgHe.hs_mul_le_mul | (intros; apply GlobalTheory.CompanionTheory.RgHe.hs_mul_le_mul <;> assumption)
end _root_.GlobalTheory.T
