-- Prove2me | Theorems.hex_17.hex_59.Thm_GlobalTheory_CompanionTheory_BZPsiPG_FibKer_exists_sum_eq_zero_abs
-- name    : GlobalTheory.CompanionTheory.BZPsiPG.FibKer.exists_sum_eq_zero_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:38.207021+00:00
-- url     : https://prove2.me/theorems/17590090-95a4-5941-9e15-73576b5fc30a
-- title:
--   Fib Ker: exists sum eq zero abs
-- statement:
--   The Fib Ker construction uses the exists sum eq zero abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwKerOfFibIntEqZero.lean#L81-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwKerOfFibIntEqZero.lean#L81-L119

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTopRepresentationStatement
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothFibreActionStatement
import Definitions.hex_77.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticePeriodicityStatement
import Definitions.hex_d6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCosetIndicatorSumStatement
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCosetIndicatorSumStatement
import Definitions.hex_0b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureCosetNeZeroStatement
import Definitions.hex_e8.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionTranslateJacquetKernelStatement
import Definitions.hex_14.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionJacquetKernelStatement
import Definitions.hex_21.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureKernelMemJacquetKernelStatement
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteJacquetKernelCommonLatticeStatement
import Definitions.hex_a0.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelLatticeConjCompactStatement
import Definitions.hex_48.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionUnipotentActionStatement
import Definitions.hex_8d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFibreFunctionsCompactStatement
import Definitions.hex_3a.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedVanishingOnCompactStatement
import Definitions.hex_06.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerOfFibIntEqZero
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPsiPG.FibKer.exists_sum_eq_zero_abs (n : ℕ) {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ (Multiplicative (Fin n → k)) Y) (hρ : IsSmooth ρ)
    (ρ' : Representation ℂ (Multiplicative (Fin n → k)) X) (hρ' : IsSmooth ρ')
    (S : Set (GL (Fin n) k)) (hS : ∀ κ ∈ S, κ ∈ GlobalTheory.SplitWeil.KO k (Fin n))
    (F : GL (Fin n) k → X →ₗ[ℂ] Y)
    (hF : ∀ κ ∈ S, ∀ y x, F κ (ρ' y x) = ρ (mulH κ y) (F κ x))
    (hinj : ∀ x, (∀ κ ∈ S, F κ x = 0) → x = 0)
    (x : X) (hx : ∀ κ ∈ S, F κ x ∈ twKer ρ ⊤ 1) (hfin : ((fun κ => F κ x) '' S).Finite) :
    ∃ T : Finset (Multiplicative (Fin n → k)), T.Nonempty ∧ ∑ y ∈ T, ρ' y x = 0 := by sorry
