-- Prove2me | Theorems.hex_0a.hex_89.Thm_GlobalTheory_CompanionTheory_BZSeg_NuPairIrr_step
-- name    : GlobalTheory.CompanionTheory.BZSeg.NuPairIrr.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:58.39548+00:00
-- url     : https://prove2.me/theorems/0a89151a-d591-5be4-a42f-6fe933b06525
-- title:
--   Nu Pair Irr: step
-- statement:
--   The Nu Pair Irr construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LUnlinkedIrr.lean#L162-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LUnlinkedIrr.lean#L162-L189

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_df.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetSubLeftOfAdmissible
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Definitions.hex_7b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducible
import Definitions.hex_9b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardQuotientGenericOfIrreducible
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_ef.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LUnlinkedIrr
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSeg GlobalTheory.CompanionTheory.BZSeg.NuPairIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZSeg.NuPairIrr.step {h : ℕ} (Δ : Fin h → Segment k) (hun : ∀ i j, ¬ (Δ i).Linked (Δ j)) (u : List (IrrGL k))
    (H1 : ∀ w ∈ u, ∃ i, w ∈ decWord (Δ i) ∧ top (Δ i) ∈ u)
    (H2 : ∀ w ∈ u, ∃ j, w.nu 1 ∈ decWord (Δ j) ∧ ∃ t ∈ u, t.nu 1 = (Δ j).first)
    (i : Fin h) (hi : top (Δ i) ∈ u) : ∃ m, top (Δ m) ∈ u ∧ ∃ n : ℕ, 0 < n ∧ top (Δ m) = (top (Δ i)).nu (n : ℂ) := by sorry
