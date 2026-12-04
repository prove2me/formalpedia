-- Prove2me | Theorems.hex_0c.hex_4f.Thm_GlobalTheory_PeriodMean_exists_family
-- name    : GlobalTheory.PeriodMean.exists_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:32:00.085585+00:00
-- url     : https://prove2.me/theorems/0c4f43d7-7a2e-58ca-a911-6e679edd6cc5
-- title:
--   Period Mean: exists family
-- statement:
--   The Period Mean construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanLogPeriodConjugatesEqChowlaSelberg.lean#L48-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeanLogPeriodConjugatesEqChowlaSelberg.lean#L48-L117

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_ff.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogLieNormSqEqMeanLogEta
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEllipticCurvePolarisedLatticeFamilyStatement
import Definitions.hex_62.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVarietyStatement
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_13.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvrStatement
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_e0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelberg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodMean
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CommonField
open scoped UpperHalfPlane nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.PeriodMean.exists_family (h2 : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (hσ : ¬ ComplexEmbedding.IsReal σ)
    (𝔟 : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰) (Lc : ClassGroup (𝓞 K) → PeriodPair) (h𝔟 : ∀ C, ClassGroup.mk0 (𝔟 C) = C)
    (hLc : ∀ C z, z ∈ (Lc C).lattice ↔ ∃ a ∈ (𝔟 C : Ideal (𝓞 K)), z = σ (a : K))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] :
    ∃ (N : IntermediateField ℚ ℂ) (_ : NumberField N) (c₄ : N) (Δ : (𝓞 N)ˣ) (L : (N →+* ℂ) → PeriodPair) (c : ℂ),
      M ≤ N ∧ (∀ s : N →+* ℂ, s c₄ = 12 * (L s).g₂ ∧ s (Δ : 𝓞 N) = (L s).g₂ ^ 3 - 27 * (L s).g₃ ^ 2) ∧ c ≠ 0 ∧
      (∀ z, z ∈ (L (algebraMap N ℂ)).lattice ↔ ∃ x ∈ I.1, z = c * σ x) ∧
      (∑ s, Real.log (latticeArea (L s))) / Module.finrank ℚ N =
        (∑ C, Real.log (latticeNormDisc (Lc C))) / (6 * Fintype.card (ClassGroup (𝓞 K))) := by sorry
