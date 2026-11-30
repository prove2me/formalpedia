-- Prove2me | Theorems.hex_18.hex_71.Thm_GlobalTheory_GLm_isChar_mem_adjoin_exp
-- name    : GlobalTheory.GLm.isChar_mem_adjoin_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:08:11.240816+00:00
-- url     : https://prove2.me/theorems/1871c97a-90bc-44df-9b08-ccc8306a3e66
-- title:
--   GLm: is Char mem adjoin exp
-- statement:
--   The GLm construction uses the is Char mem adjoin exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepMemCyclotomicAdjoin.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepMemCyclotomicAdjoin.lean#L31-L40

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepMemCyclotomicAdjoin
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

theorem GlobalTheory.GLm.isChar_mem_adjoin_exp :
    ∀ (G : Type) [Group G] [Fintype G] (χ : G → ℂ) (N : ℕ), 0 < N → Nat.card G ∣ N → IsChar χ →
      ∀ x, χ x ∈
        IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))} := by sorry
