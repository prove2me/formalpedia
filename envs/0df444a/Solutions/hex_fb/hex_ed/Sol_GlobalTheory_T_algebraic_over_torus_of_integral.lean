-- Prove2me | solution 1 for GlobalTheory.T.algebraic_over_torus_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:07:48.967059+00:00
-- url     : https://prove2.me/submissions/7d13d5bc-b6b9-4cd2-9be7-d58a392a3eaf

import Mathlib
import Definitions.hex_7d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicOverTorusOfIntegral
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_ab.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicOverTorusOfIntegralStatement
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_CompanionTheory_GeoTorus_isAlgebraic_of_integral_torusS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] {d : ℕ} (t : Fin d → Rˣ), (∀ r : R, IsIntegral (torusS K t Finset.univ) r) → Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun k => (t k : R))) R := by
  first | exact @GlobalTheory.CompanionTheory.GeoTorus.isAlgebraic_of_integral_torusS | exact GlobalTheory.CompanionTheory.GeoTorus.isAlgebraic_of_integral_torusS | (intros; apply GlobalTheory.CompanionTheory.GeoTorus.isAlgebraic_of_integral_torusS <;> assumption)
end _root_.GlobalTheory.T
