-- Prove2me | Theorems.hex_21.hex_4a.Thm_GlobalTheory_T_exists_integral_dual_of_independentModUniformizer
-- name    : GlobalTheory.T.exists_integral_dual_of_independentModUniformizer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:29:46.340505+00:00
-- url     : https://prove2.me/theorems/214a3db2-fdee-5eb3-b025-0413ac7ce8cc
-- title:
--   T: exists integral dual of independent Mod Uniformizer
-- statement:
--   The T construction uses the exists integral dual of independent Mod Uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizerStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizerStatement.lean#L7-L12

import Mathlib
import Definitions.hex_7e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralDualOfIndependentModUniformizer
import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_89.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralDualOfIndependentModUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_dual_of_independentModUniformizer : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L),
    Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) →
    ∀ (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (z : ι → Fin m → L), (∀ i r, z i r ∈ Formalism.UG.intL L) →
    GlobalTheory.Hk3.IntWitt.IndepMod ϖ z →
    ∃ a : ι → Fin m → L, (∀ i r, a i r ∈ Formalism.UG.intL L) ∧ ∀ i j, ∑ r, a i r * z j r = if i = j then 1 else 0 := by sorry
