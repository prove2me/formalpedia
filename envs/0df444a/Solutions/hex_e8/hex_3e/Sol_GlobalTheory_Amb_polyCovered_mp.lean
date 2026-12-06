-- Prove2me | solution 1 for GlobalTheory.Amb.polyCovered_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:24:02.276281+00:00
-- url     : https://prove2.me/submissions/2ff9d340-7493-45d1-bba2-18bd8c7597a1

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_Amb_polyCovered_pSpace
import Theorems.hex_2a.hex_8b.Thm_GlobalTheory_Amb_polyCovered_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb
variable (k : Type) [CommRing k]
namespace GlobalTheory.Amb
theorem _root_.solution [IsDomain k] : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ), PolyCovered (mpStr k m n) (∑ i, n i)
  | 0, n => by
    rw [Fin.sum_univ_one]
    exact polyCovered_pSpace (n 0)
  | m + 1, n => by
    have h := polyCovered_pullback (toSpecBase k (n 0)) (mpStr k m (Fin.tail n)) (n 0) (∑ i, Fin.tail n i)
      (polyCovered_pSpace (n 0)) (solution m (Fin.tail n))
    rw [Fin.sum_univ_succ]
    exact h
end GlobalTheory.Amb
