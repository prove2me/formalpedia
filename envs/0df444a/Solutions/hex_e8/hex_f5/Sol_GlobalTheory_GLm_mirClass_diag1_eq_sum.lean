-- Prove2me | solution 1 for GlobalTheory.GLm.mirClass_diag1_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:08:09.641465+00:00
-- url     : https://prove2.me/submissions/2842923b-3a4d-468e-b29b-4c5de579b544

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivativesStatement
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfanStatement
import Definitions.hex_cb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClassFunctionBernsteinZelevinskyDerivativeStatement
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Theorems.hex_6b.hex_fa.Thm_GlobalTheory_GLm_inMir_diag1_succ
import Theorems.hex_20.hex_58.Thm_GlobalTheory_T_isClassFunction_bernsteinZelevinskyDerivative
import Theorems.hex_85.hex_4b.Thm_GlobalTheory_T_mirabolicConjInvariant_eq_sum_induced_derivatives
import Theorems.hex_59.hex_88.Thm_GlobalTheory_T_mirabolicInduction_blockDiag_eq_harishChandra_gelfandGraev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm
namespace GlobalTheory.GLm
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) , ψ ≠ 1 → ∀ (k : ℕ) (F : Gn g (k + 1) → ℂ), IsMirClass F → ∀ h : Gn g k, F (diag1 h (k + 1)) = ∑ i ∈ Finset.range (k + 1), hc i (k - i) (der ψ i F) (gg ψ (k - i)) k h := by
  intro g inst ψ hψ k F hF h
  rw [GlobalTheory.T.mirabolicConjInvariant_eq_sum_induced_derivatives g ψ hψ (k + 1) F (by omega) hF (diag1 h (k + 1)) (inMir_diag1_succ h)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact GlobalTheory.T.mirabolicInduction_blockDiag_eq_harishChandra_gelfandGraev g ψ i k (der ψ i F) hik (GlobalTheory.T.isClassFunction_bernsteinZelevinskyDerivative g ψ i (k + 1) F (by omega) hF) h
end GlobalTheory.GLm
