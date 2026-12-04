-- Prove2me | Theorems.hex_38.hex_e7.Thm_CompanionTheory_WaveGrid_TypeHC_exists_place
-- name    : CompanionTheory.WaveGrid.TypeHC.exists_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:25.366679+00:00
-- url     : https://prove2.me/theorems/38e7a004-a8c9-5cb4-a581-22dad30528d3
-- title:
--   Type HC: exists place
-- statement:
--   The Type HC construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/TypeHC.lean#L114-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/TypeHC.lean#L114-L155

import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SupExistsOfInterlaced
import Definitions.hex_51.hex_9a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsBisTer
import Mathlib
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_63.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DiscreteSeriesUnitarySmoothBasicImports
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_89.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_WeilFormulaIntegrableComplexImports
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_70.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientBoundStatement
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
import Definitions.hex_a0.hex_fc.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_IsData
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b0.hex_44.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TypeHC
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.TypeHC

theorem CompanionTheory.WaveGrid.TypeHC.exists_place : ∃ Cb : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp)) (π' : Mx P.k P.r → (Wq →L[ℂ] Wq))
    (μW μW' : Measure (Formalism.QuantumDeterminants.Mt P.k P.r)) (l0 : ℕ), Q.IsPlace P z z' π π' → 2 ≤ P.k → 1 ≤ l0 → l0 ≤ P.k →
    B.IsHaarOn (Formalism.QuantumDeterminants.UWset P.k P.r z) μW → μW Set.univ = 1 →
    B.IsHaarOn (Formalism.QuantumDeterminants.UWset P.k P.r z') μW' → μW' Set.univ = 1 →
    ∃ p : KB.Pl P Wp Wq, p.l0 = l0 ∧ p.T.base.z = z ∧ p.T.base.z' = z' ∧ p.T.base.π = π ∧ p.T.base.π' = π' ∧
      p.T.base.μW = μW ∧ p.T.base.μN = D.muN P.k P.r ∧ p.T.base.μW' = μW' ∧
      KB.InDDplus2 P p.l0 p.T.base Cb p.Θ := by sorry
