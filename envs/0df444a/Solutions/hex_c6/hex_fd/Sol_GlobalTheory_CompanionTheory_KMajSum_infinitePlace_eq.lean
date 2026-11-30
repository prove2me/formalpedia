-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMajSum.infinitePlace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:55.998856+00:00
-- url     : https://prove2.me/submissions/0e6c5a88-162a-4ee7-b9ff-df9a3d2a4cfb

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.KMajSum
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (v w : InfinitePlace K) : v = w := by
  have h1 := IsTotallyComplex.finrank K
  have h3 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have h4 := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h5 : Fintype.card (InfinitePlace K) ≤ 1 := by omega
  exact Fintype.card_le_one_iff.1 h5 v w
end GlobalTheory.CompanionTheory.KMajSum
