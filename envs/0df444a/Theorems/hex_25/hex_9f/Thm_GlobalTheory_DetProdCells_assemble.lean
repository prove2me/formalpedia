-- Prove2me | Theorems.hex_25.hex_9f.Thm_GlobalTheory_DetProdCells_assemble
-- name    : GlobalTheory.DetProdCells.assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:59:38.635761+00:00
-- url     : https://prove2.me/theorems/259fb7bb-fbcd-512f-b7f8-7e8dc5f1dc9b
-- title:
--   Det Prod Cells: assemble
-- statement:
--   The Det Prod Cells construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubSmulMemOfEquiv.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubSmulMemOfEquiv.lean#L107-L121

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells
variable {G H V X Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.DetProdCells.assemble (ρ : Representation ℂ G V) (s : H →* G) {N : ℕ} (S : Fin (N + 1) → Subrepresentation ρ)
    (hmono : Monotone S) (h0 : S 0 = ⊥) (htop : S (Fin.last N) = ⊤) (τ : Representation ℂ H X) (z : H) (c : ℂ)
    (t₀ : Fin N) (h1 : Nonempty (Representation.Equiv ((subQuot (S t₀.succ) (S t₀.castSucc)).comp s) τ))
    (h2 : ∀ t, t ≠ t₀ → ∀ x, subQuot (S t.succ) (S t.castSucc) (s z) x = c • x) :
    ∃ S' : Fin (N + 1) → Subrepresentation (ρ.comp s), Monotone S' ∧ S' 0 = ⊥ ∧ S' (Fin.last N) = ⊤ ∧
      ∃ t₀ : Fin N, Nonempty ((subQuot (S' t₀.succ) (S' t₀.castSucc)).Equiv τ) ∧
        ∀ t, t ≠ t₀ → ∀ w ∈ (S' t.succ).toSubmodule, ρ.comp s z w - c • w ∈ (S' t.castSucc).toSubmodule := by sorry
