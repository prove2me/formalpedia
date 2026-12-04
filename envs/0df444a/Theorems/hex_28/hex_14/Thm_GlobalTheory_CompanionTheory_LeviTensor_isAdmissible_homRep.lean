-- Prove2me | Theorems.hex_28.hex_14.Thm_GlobalTheory_CompanionTheory_LeviTensor_isAdmissible_homRep
-- name    : GlobalTheory.CompanionTheory.LeviTensor.isAdmissible_homRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:52.003524+00:00
-- url     : https://prove2.me/theorems/2814afe6-9ae2-5280-982e-ea1dad7352ac
-- title:
--   Levi Tensor: is Admissible hom Rep
-- statement:
--   The Levi Tensor construction uses the is Admissible hom Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L214-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviIrreducibleTensorDecomposition.lean#L214-L250

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_be.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalOfSmIndFixed
import Definitions.hex_67.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrreducibleOfFixed
import Definitions.hex_bd.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfSumApplyEqZero
import Definitions.hex_4a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviTensor
variable {G H V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V]
omit [IsTopologicalGroup G] [IsTopologicalGroup H]

theorem GlobalTheory.CompanionTheory.LeviTensor.isAdmissible_homRep {X : Type} [AddCommGroup X] [Module ℂ X] {ρ : Representation ℂ (G × H) V}
    {σ : Representation ℂ G X} (ha : IsAdmissible ρ) (hσ : σ.IsIrreducible) {K : Subgroup G}
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) {u : X} (hu : u ≠ 0)
    (hfix : ∀ x ∈ K, σ x u = u) : IsAdmissible (homRep ρ σ) := by sorry
