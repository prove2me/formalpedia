-- Prove2me | solution 1 for GlobalTheory.LB.resG_injective_of_eq_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:08:11.758278+00:00
-- url     : https://prove2.me/submissions/e01201f8-ebc9-460d-933d-1619f7ccb69a

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec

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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.LB
variable {X Y : Scheme.{0}} {U₀ U₁ : X.Opens} (u : Γ(X, U₀ ⊓ U₁)ˣ)
namespace GlobalTheory.LB
theorem _root_.solution {U V : X.Opens} (hU : IsAffineOpen U) {a : Γ(X, U)}
    (ha : a ∈ nonZeroDivisors Γ(X, U)) (hV : V = X.basicOpen a) (h : V ≤ U) :
    Function.Injective (resG X h) := by
  subst hV
  have := hU.isLocalization_basicOpen a
  exact IsLocalization.injective Γ(X, X.basicOpen a) (Submonoid.powers_le.2 ha)
end GlobalTheory.LB
