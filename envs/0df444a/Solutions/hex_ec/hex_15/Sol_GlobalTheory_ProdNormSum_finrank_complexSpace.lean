-- Prove2me | solution 1 for GlobalTheory.ProdNormSum.finrank_complexSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:11:50.799809+00:00
-- url     : https://prove2.me/submissions/dc35641c-dc6d-4132-af4e-fbe33441d18e

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum
namespace GlobalTheory.ProdNormSum
theorem _root_.solution (n : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
end GlobalTheory.ProdNormSum
