-- Prove2me | Theorems.hex_29.hex_0b.Thm_GlobalTheory_FinGL_Mir_mem_pat
-- name    : GlobalTheory.FinGL.Mir.mem_pat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:24:04.817646+00:00
-- url     : https://prove2.me/theorems/290bcd43-6c31-5c6d-9512-c7ca9c0a319a
-- title:
--   Mir: mem pat
-- statement:
--   The Mir construction uses the mem pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L243-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L243-L245

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

theorem GlobalTheory.FinGL.Mir.mem_pat {a e e' m : ℕ} {u : GL (Fin n) F} : u ∈ pat F n a e e' m ↔ u ∈ unip F n ∧
    ∀ i j : Fin n, i < j → (i.val = a ∧ j.val < e) ∨ (e' ≤ i.val ∧ j.val = m) →
      (u : Matrix (Fin n) (Fin n) F) i j = 0 := by sorry
