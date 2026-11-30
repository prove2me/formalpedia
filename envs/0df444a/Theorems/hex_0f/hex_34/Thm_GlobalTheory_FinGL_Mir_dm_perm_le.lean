-- Prove2me | Theorems.hex_0f.hex_34.Thm_GlobalTheory_FinGL_Mir_dm_perm_le
-- name    : GlobalTheory.FinGL.Mir.dm_perm_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:51.167405+00:00
-- url     : https://prove2.me/theorems/0f346860-f885-52af-9d0f-0c0b7809860e
-- title:
--   Mir: dm perm le
-- statement:
--   The Mir construction uses the dm perm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L492-L515
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L492-L515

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

theorem GlobalTheory.FinGL.Mir.dm_perm_le (σ : Equiv.Perm (Fin n))
    (hσ : ∀ g : GL (Fin n) F, (∀ a j, (g : Matrix (Fin n) (Fin n) F) a j = if a = σ j then 1 else 0) → g ∈ P)
    (Ed Ed' : Fin n → Fin n → Prop) [DecidableRel Ed] [DecidableRel Ed'] {a e e' m a₁ e₁ e₁' m₁ : ℕ}
    (h1 : ∀ i j : Fin n, j < i ∨ (i < j ∧ ((i.val = a ∧ j.val < e) ∨ (e' ≤ i.val ∧ j.val = m))) →
      σ j < σ i ∨ (σ i < σ j ∧ (((σ i).val = a₁ ∧ (σ j).val < e₁) ∨ (e₁' ≤ (σ i).val ∧ (σ j).val = m₁))))
    (h2 : ∀ i j : Fin n, (Ed i j ∧ Ed' (σ i) (σ j)) ∨ (¬ Ed i j ∧ ¬ Ed' (σ i) (σ j)) ∨
      σ j < σ i ∨ (σ i < σ j ∧ (((σ i).val = a₁ ∧ (σ j).val < e₁) ∨ (e₁' ≤ (σ i).val ∧ (σ j).val = m₁)))) :
    dm π ψ (pat F n a e e' m) (edgeSum Ed) ≤ dm π ψ (pat F n a₁ e₁ e₁' m₁) (edgeSum Ed') := by sorry
