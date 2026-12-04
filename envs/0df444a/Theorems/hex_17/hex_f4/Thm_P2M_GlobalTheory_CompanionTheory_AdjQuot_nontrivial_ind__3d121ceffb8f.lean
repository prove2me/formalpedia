-- Prove2me | Theorems.hex_17.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_ind__3d121ceffb8f
-- name    : P2M_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_ind__3d121ceffb8f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:28.164543+00:00
-- url     : https://prove2.me/theorems/17f49a9f-39da-5d51-92e1-db08b6b269ed
-- title:
--   P2 M Global Theory Companion Theory Adj Quot nontrivial ind  3d121ceffb8f: P2 M Global Theory Companion Theory Adj Quot nontrivial ind  3d121ceffb8f
-- statement:
--   The P2 M Global Theory Companion Theory Adj Quot nontrivial ind  3d121ceffb8f construction uses the P2 M Global Theory Companion Theory Adj Quot nontrivial ind  3d121ceffb8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentQuotientOfTwoSegment.lean#L104-L108

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.ProdReorder
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjQuot
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  {r t N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_ind__3d121ceffb8f (e : r + t = N) (A : Representation ℂ (GL (Fin r) k) V)
    (C : Representation ℂ (GL (Fin t) k) U) (hA : IsSmooth A) (hC : IsSmooth C) [Nontrivial V] [Nontrivial U] :
    Nontrivial (IndSp (two (stdSum e)) ((extTensor A C).comp (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom)) := by sorry

alias «GlobalTheory».«CompanionTheory».«AdjQuot».«nontrivial_ind₂» := P2M_GlobalTheory_CompanionTheory_AdjQuot_nontrivial_ind__3d121ceffb8f
