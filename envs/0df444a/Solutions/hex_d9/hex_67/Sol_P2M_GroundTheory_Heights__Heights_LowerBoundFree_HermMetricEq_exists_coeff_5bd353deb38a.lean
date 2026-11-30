-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_exists_coeff_5bd353deb38a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:23:50.443652+00:00
-- url     : https://prove2.me/submissions/9a52b441-de15-4e10-841d-10f467179c59

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Theorems.hex_d5.hex_50.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_of_isFrameOver_1fe9b1f02d47

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {W : ChartBundle ℤ (segreCoord y) N E} {c : (k : K) → ι k} {f : Ω}
    {b : Fin N → E} (hb : IsFrameOver y W c f b) (hz : z ∈ mcPts (mCoordIdeal y))
    (hd : InFrameDomain y c f z) {b' : Fin N → E}
    (hb' : ∀ q, IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z (b' q)) :
    ∃ S : Matrix (Fin N) (Fin N) Ω, (∀ p q, IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y (S p q) z) ∧
      ∀ q, b' q = ∑ p, S p q • b p := by
  choose a ha hae using fun q => (isFrameAt_of_isFrameOver hb hz hd).2 _ (hb' q)
  exact ⟨Matrix.of fun p q => a q p, fun p q => ha q p, fun q => hae q⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
