-- Prove2me | Theorems.hex_07.hex_5d.Thm_GlobalTheory_FlagUnfold_sum_covol_le
-- name    : GlobalTheory.FlagUnfold.sum_covol_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:44:53.847384+00:00
-- url     : https://prove2.me/theorems/075df19f-5a7b-525f-b6f9-e2cdd98dd524
-- title:
--   Flag Unfold: sum covol le
-- statement:
--   The Flag Unfold construction uses the sum covol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnfoldingBound.lean#L88-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnfoldingBound.lean#L88-L166

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPoints
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsSatFlag
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlagStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisChangeModelsStatement
import Definitions.hex_f6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModelsStatement
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolProdLeTsumSlices
import Definitions.hex_0d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliserStatement
import Definitions.hex_a1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqMeasureInterFundamentalDom
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnfoldingBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_60.hex_47.Thm_GlobalTheory_GaugeProd_Asym_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagUnfold

theorem GlobalTheory.FlagUnfold.sum_covol_le {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [T2Space G₁] [LocallyCompactSpace G₁] [SecondCountableTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [SecondCountableTopology G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (μ₁ : Measure G₁) (μ₂ : Measure G₂) [SigmaFinite μ₁] [SigmaFinite μ₂] [μ₁.IsMulLeftInvariant]
    [μ₂.IsMulLeftInvariant] (Γ : Subgroup (G₁ × G₂)) (K : Subgroup G₂) (hc : (Γ : Set (G₁ × G₂)).Countable)
    (hfin : ∀ C, IsCompact C → ((Γ : Set (G₁ × G₂)) ∩ C).Finite) (hinj : ∀ γ ∈ Γ, γ.1 = 1 → γ = 1)
    (hKc : IsCompact (K : Set G₂)) (hKo : IsOpen (K : Set G₂)) :
    μ₂ K * ∑' d : Quot (dcRel Γ K),
      covol {g | ∃ γ ∈ Γ, γ.1 = g ∧ (Quot.out d)⁻¹ * γ.2 * Quot.out d ∈ K} μ₁ Set.univ ≤
      covol (Γ : Set (G₁ × G₂)) (μ₁.prod μ₂) Set.univ := by sorry
