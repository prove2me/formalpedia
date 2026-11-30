-- Prove2me | Theorems.hex_2e.hex_36.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil_mul
-- name    : GlobalTheory.Cris.ExpBij.dpow_mem_dpFil_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:40:36.591874+00:00
-- url     : https://prove2.me/theorems/2e365406-9ac8-5081-9245-a3a2f9351011
-- title:
--   Exp Bij: dpow mem dp Fil mul
-- statement:
--   The Exp Bij construction uses the dpow mem dp Fil mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L139-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerFiltration.lean#L139-L196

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

theorem GlobalTheory.Cris.ExpBij.dpow_mem_dpFil_mul {m : ℕ} (hm : 1 ≤ m) {a : B}
    (ha : a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ m) (n : ℕ) :
    δ.dpow n a ∈ _root_.GlobalTheory.Cris.ExpBij.dpFil δ (n * m) := by sorry
