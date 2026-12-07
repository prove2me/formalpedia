-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegTwo.toQuot_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:21.501359+00:00
-- url     : https://prove2.me/submissions/a4cadbe0-7126-43fe-a392-a89c79df02f8

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SegTwo
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (P : Representation ℂ G V)
    (C : Subrepresentation P) (v : V) : toQuot P C v = 0 ↔ v ∈ C.toSubmodule := by
  show (Submodule.Quotient.mk _ : _ ⧸ _) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl
end GlobalTheory.CompanionTheory.SegTwo
