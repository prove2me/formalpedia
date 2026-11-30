-- Prove2me | solution 1 for LevelTowerAlt.le_mCoordIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:31.280632+00:00
-- url     : https://prove2.me/submissions/2ed76ede-b573-44d9-84c4-136909c5fcf3

import Mathlib
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_d0.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideRest
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace LevelTowerAlt
theorem _root_.solution {Ω : Type} [Field Ω] {P : Ideal (MRing J)} (hP : IsMultiHomogIdeal P) {w : (Σ k, J k) → Ω}
    (h : ∀ g ∈ P, aeval w g = 0) : P ≤ mCoordIdeal w := by
  obtain ⟨S, hS, rfl⟩ := hP
  refine Ideal.span_le.2 fun g hg => ?_
  obtain ⟨d, hd⟩ := hS g hg
  exact Gf.mem_mCoordIdeal hd (h g (Ideal.subset_span hg))
end LevelTowerAlt
