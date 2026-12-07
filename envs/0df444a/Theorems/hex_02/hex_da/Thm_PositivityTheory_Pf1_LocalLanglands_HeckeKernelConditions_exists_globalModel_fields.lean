-- Prove2me | Theorems.hex_02.hex_da.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_exists_globalModel_fields
-- name    : PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.exists_globalModel_fields
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:56:50.884252+00:00
-- url     : https://prove2.me/theorems/02da4645-a784-562f-bbf8-e0c39e7f0885
-- title:
--   Hecke Kernel Conditions: exists global Model fields
-- statement:
--   The Hecke Kernel Conditions construction uses the exists global Model fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/WeilEquivOfLocalDegreeOne.lean#L170-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/WeilEquivOfLocalDegreeOne.lean#L170-L243

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_ca.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocalExtensionOfFiniteIndexWeilSubgroupStatement
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_37.hex_15.Def_GroundTheory_GlobalFields_TateThesis_EulerFactors
import Definitions.hex_cd.hex_fa.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_CompletionsOverBasisRepr
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3b.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_WeilEquivOfLocalDegreeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions

theorem PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.exists_globalModel_fields {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {K : Type} [Field K] [NumberField K]
    [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)} (h : IsPlaceOver A v) (N : Subgroup (Weil h))
    (hN : N.FiniteIndex) (hopen : IsOpen {σ : Ine (F := K) A | ineIncl h σ ∈ N})
    {r : ℕ} (E : Fin r → IntermediateField K Ω) (hE : ∀ i, FiniteDimensional K (E i)) :
    ∃ F F' : IntermediateField K Ω, FiniteDimensional K F' ∧ F ≤ F' ∧ IsTotallyComplex F ∧
      (∀ (σ : Weil h) (x : F), (σ : G K Ω) (x : Ω) = x) ∧
      (∀ σ : Weil h, (∀ x : F', (σ : G K Ω) (x : Ω) = x) → σ ∈ N) ∧
      (∀ τ : G K Ω, (∀ x : F, τ (x : Ω) = x) → ∃ σ : Weil h, ∀ x : F', (σ : G K Ω) (x : Ω) = τ x) ∧
      (∀ τ : G K Ω, (∀ x : F, τ (x : Ω) = x) → ∀ x ∈ F', τ x ∈ F') ∧
      (∀ i, E i ≤ F') := by sorry
