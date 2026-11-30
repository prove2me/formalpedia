-- Prove2me | Theorems.hex_30.hex_37.Thm_GlobalTheory_PhiGam_PolarKernel_exists_finite_le_sup
-- name    : GlobalTheory.PhiGam.PolarKernel.exists_finite_le_sup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:30.996255+00:00
-- url     : https://prove2.me/theorems/3037ea70-8fea-4715-8f91-57db95386f64
-- title:
--   Polar Kernel: exists finite le sup
-- statement:
--   The Polar Kernel construction uses the exists finite le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L55-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L55-L72

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaMinusOneDivVariablePolarKernelLeSenWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarKernel
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]

theorem GlobalTheory.PhiGam.PolarKernel.exists_finite_le_sup (N : Submodule k⟦X⟧ V) (hN : N.FG) (a : ℤ) (m : ℕ) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧
      (sh a N).restrictScalars k ≤ S ⊔ (sh (a + m) N).restrictScalars k := by sorry
