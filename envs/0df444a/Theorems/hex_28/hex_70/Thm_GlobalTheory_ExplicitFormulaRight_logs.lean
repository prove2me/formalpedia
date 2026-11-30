-- Prove2me | Theorems.hex_28.hex_70.Thm_GlobalTheory_ExplicitFormulaRight_logs
-- name    : GlobalTheory.ExplicitFormulaRight.logs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:35:04.907957+00:00
-- url     : https://prove2.me/theorems/28702f9b-029a-5e1c-93fe-6f961606a6de
-- title:
--   Explicit Formula Right: logs
-- statement:
--   The Explicit Formula Right construction uses the logs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaDirichletZerosRightHalf.lean#L125-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitFormulaDirichletZerosRightHalf.lean#L125-L171

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZeroCountHolds
import Definitions.hex_b3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaClosedStatement
import Definitions.hex_28.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DirichletLZerosEqPrimitiveCharacterZerosStatement
import Definitions.hex_6b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDirichletLFunctionZeroGapNearOneStatement
import Definitions.hex_86.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.ExplicitFormulaRight
open GlobalTheory.Mem.An

theorem GlobalTheory.ExplicitFormulaRight.logs {N q u T : ℝ} (hN : 1 ≤ N) (hq : N ≤ q) (hT : 2 ≤ T) (hu : T ≤ u) {L : ℝ}
    (hL : L = Real.log (q * u * T)) :
    1 ≤ L ∧ Real.log (N * u * T) ^ 2 ≤ L ^ 2 ∧ Real.log (N * u) ≤ L ^ 2 ∧
      Real.log (3 * N) ^ 2 ≤ L ^ 2 ∧ Real.log (N * T) ^ 2 ≤ L ^ 2 ∧
      (Nat.log 2 ⌊u⌋₊ : ℝ) * Real.log q ≤ 2 * L ^ 2 := by sorry
