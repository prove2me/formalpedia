-- Prove2me | Theorems.hex_0b.hex_7e.Thm_GlobalTheory_FinGL_Mir_dm_chain
-- name    : GlobalTheory.FinGL.Mir.dm_chain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:35.386854+00:00
-- url     : https://prove2.me/theorems/0b7e7ff7-1cbe-58b0-b217-a53dc5485b01
-- title:
--   Mir: dm chain
-- statement:
--   The Mir construction uses the dm chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L432-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L432-L450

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
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]

theorem GlobalTheory.FinGL.Mir.dm_chain (hψ : ψ ≠ 1) (hU : unip F n ≤ P) (Ed : Fin n → Fin n → Prop) [DecidableRel Ed]
    (hE : ∀ i j, Ed i j → j.val = i.val + 1) {a m : Fin n} (ham : a < m) :
    dm π ψ (pat F n 0 0 (a + 1) m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) =
      dm π ψ (pat F n a m m m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) := by sorry
