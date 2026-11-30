-- Prove2me | Theorems.hex_23.hex_6c.Thm_GlobalTheory_CompanionTheory_GeoTorus_isAlgebraic_unit_zpow
-- name    : GlobalTheory.CompanionTheory.GeoTorus.isAlgebraic_unit_zpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:37.921039+00:00
-- url     : https://prove2.me/theorems/236c0530-501d-5538-88cb-dfffa0916c2c
-- title:
--   Geo Torus: is Algebraic unit zpow
-- statement:
--   The Geo Torus construction uses the is Algebraic unit zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicOverTorusOfIntegral.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicOverTorusOfIntegral.lean#L23-L28

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicOverTorusOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus

theorem GlobalTheory.CompanionTheory.GeoTorus.isAlgebraic_unit_zpow {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    (A : Subalgebra K R) (u : Rˣ) (hu : (u : R) ∈ A) (m : ℤ) : IsAlgebraic A ((u ^ m : Rˣ) : R) := by sorry
