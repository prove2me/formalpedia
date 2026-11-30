-- Prove2me | Theorems.hex_47.hex_b7.Thm_GlobalTheory_Lin_ZeroSum_mem_disc
-- name    : GlobalTheory.Lin.ZeroSum.mem_disc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:33:11.858387+00:00
-- url     : https://prove2.me/theorems/47b74b05-b17b-5288-ba59-694fd0d7075c
-- title:
--   Zero Sum: mem disc
-- statement:
--   The Zero Sum construction uses the mem disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumRpowZerosLe.lean#L10-L32

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogFreeZeroDensityDirichletOneModulusStatement
import Definitions.hex_c4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedDerivLogDerivDirichletLViaNearbyZerosStatement
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLe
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
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.ZeroSum

theorem GlobalTheory.Lin.ZeroSum.mem_disc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} {ρ : ℂ}
    (h : ρ ∈ zerosBox χ (1 / 2) T) :
    ⌊ρ.im⌋ ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ ∧ ρ ∈ zerosDisc χ (2 + ((⌊ρ.im⌋ : ℝ) : ℂ) * I) 3 := by sorry
