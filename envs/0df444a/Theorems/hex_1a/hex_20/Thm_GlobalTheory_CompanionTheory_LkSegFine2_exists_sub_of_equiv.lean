-- Prove2me | Theorems.hex_1a.hex_20.Thm_GlobalTheory_CompanionTheory_LkSegFine2_exists_sub_of_equiv
-- name    : GlobalTheory.CompanionTheory.LkSegFine2.exists_sub_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:56.338457+00:00
-- url     : https://prove2.me/theorems/1a20fbac-8bec-57b0-a78c-db2495d82e3b
-- title:
--   Lk Seg Fine2: exists sub of equiv
-- statement:
--   The Lk Seg Fine2 construction uses the exists sub of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/FineJacquetSegmentLengthTwo.lean#L139-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/FineJacquetSegmentLengthTwo.lean#L139-L154

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_99.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjective
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutationStatement
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_68.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_FineJacquetSegmentLengthTwo
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegFine2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LkSegFine2.exists_sub_of_equiv {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N) {V W Y U : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
    {A : Representation ℂ (GL (Fin N) k) V} {B : Representation ℂ (GL (Fin N) k) W}
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} {τ' : Representation ℂ (Levi k fun a => Fin (d a)) U}
    (Φ : A.Equiv B) (ψ : τ.Equiv τ')
    (H : ∃ S : Subrepresentation A, S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation A, S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac e S.toRepresentation).Equiv τ)) :
    ∃ S : Subrepresentation B, S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation B, S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac e S.toRepresentation).Equiv τ') := by sorry
