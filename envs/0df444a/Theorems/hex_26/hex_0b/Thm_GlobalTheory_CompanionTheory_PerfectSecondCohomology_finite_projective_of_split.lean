-- Prove2me | Theorems.hex_26.hex_0b.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_finite_projective_of_split
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.finite_projective_of_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:12:51.239249+00:00
-- url     : https://prove2.me/theorems/260b8817-b75d-485d-adf6-c3bf3acc57cf
-- title:
--   Perfect Second Cohomology: finite projective of split
-- statement:
--   The Perfect Second Cohomology construction uses the finite projective of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L96-L107

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.finite_projective_of_split {Y H : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup H] [Module R H]
    [Module.Finite R Y] [Module.Projective R Y] (θ : Y →ₗ[R] H) (hθ : Function.Surjective θ) (τ : Y →ₗ[R] Y)
    (h1 : ∀ y, θ y = 0 → τ y = 0) (h2 : ∀ y, θ (τ y) = θ y) : Module.Finite R H ∧ Module.Projective R H := by sorry
