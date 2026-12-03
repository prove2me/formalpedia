-- Prove2me | Theorems.hex_44.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_WallBound_three_terms
-- name    : GlobalTheory.CompanionTheory.Ar.Top.WallBound.three_terms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:33:21.426152+00:00
-- url     : https://prove2.me/theorems/44ae0f2c-d9d9-54ce-a04c-c2b7a2fa5370
-- title:
--   Wall Bound: three terms
-- statement:
--   The Wall Bound construction uses the three terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilTheorem.lean#L76-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilTheorem.lean#L76-L114

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ab.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithFunctionalLipschitzWeightsStatement
import Definitions.hex_6e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerComponentHeightBoundStatement
import Definitions.hex_c3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerGapHeightUniformBoundStatement
import Definitions.hex_a6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PerturbedWeightGapBoundsStatement
import Definitions.hex_85.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLeGapStatement
import Definitions.hex_3b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ContinuousWallBoundExtendStatement
import Definitions.hex_29.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.WallBound
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.WallBound.three_terms {q a p cs c3 c2 cp c8 v n θ L Ls md dist s : ℝ} (hcs : 0 ≤ cs) (hc8 : 0 ≤ c8) (hcp : 0 ≤ cp)
    (hv : 0 ≤ v) (hn : 0 ≤ n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 ≤ L) (hs : s = θ ^ 2)
    (hLs : Ls ≤ 3 * L) (hLs0 : 0 ≤ Ls) (hmd0 : 0 ≤ md) (hmd : md ≤ v * (c8 * (2 * θ)))
    (hsq : |a| ≤ cs * Ls * md) (hap : |a - p| ≤ c3 * s)
    (hpq : |p - q| ≤ cp * (|c2| * L) * (dist + |s - 0|)) (hdist : dist ≤ 2 * θ + n * θ ^ 2) :
    |q| ≤ (|c3| + 6 * cs * c8 * v + cp * |c2| * (3 + n)) * (θ * L) := by sorry
