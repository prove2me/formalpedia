-- Prove2me | solution 1 for GlobalTheory.T.weierstrassP_torsion_mem_and_distinct_mod_nonunits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:21.394008+00:00
-- url     : https://prove2.me/submissions/6acdd961-6db6-46dd-a6ec-a0504a755ed0

import Mathlib
import Definitions.hex_eb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorsionIntegralDistinctOfPos
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_e8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorsionIntegralDistinctOfPosStatement
import Theorems.hex_fe.hex_55.Thm_GlobalTheory_TorsionIntegralPos_torsion_integral_distinct_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : PeriodPair) (W : ValuationSubring ℂ) (m : ℕ), (2 : ℂ)⁻¹ ∈ W → (3 : ℂ)⁻¹ ∈ W → L.g₂ ∈ W → L.g₃ ∈ W → (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)⁻¹ ∈ W → 0 < m → (m : ℂ)⁻¹ ∈ W → (∀ t, (m : ℂ) * t ∈ L.lattice → t ∉ L.lattice → L.weierstrassP t ∈ W) ∧ ∀ t t', (m : ℂ) * t ∈ L.lattice → t ∉ L.lattice → (m : ℂ) * t' ∈ L.lattice → t' ∉ L.lattice → L.weierstrassP t - L.weierstrassP t' ∈ W.nonunits → t - t' ∈ L.lattice ∨ t + t' ∈ L.lattice := by
  first | exact @GlobalTheory.TorsionIntegralPos.torsion_integral_distinct_of_pos | exact GlobalTheory.TorsionIntegralPos.torsion_integral_distinct_of_pos | (intros; apply GlobalTheory.TorsionIntegralPos.torsion_integral_distinct_of_pos <;> assumption)
end _root_.GlobalTheory.T
