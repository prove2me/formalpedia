-- Prove2me | Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
-- name    : GlobalTheory.Cris.ExpBij.mul_mem_dpFil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:47:03.36661+00:00
-- url     : https://prove2.me/theorems/1eb2dca1-5e3b-4285-acce-9e5bb45e2455
-- title:
--   Exp Bij: mul mem dp Fil
-- statement:
--   The Exp Bij construction uses the mul mem dp Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L45-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L45-L61

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)

theorem GlobalTheory.Cris.ExpBij.mul_mem_dpFil {m n : ℕ} {a b : B} (ha : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m)
    (hb : b ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ n) :
    a * b ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (m + n) := by sorry
