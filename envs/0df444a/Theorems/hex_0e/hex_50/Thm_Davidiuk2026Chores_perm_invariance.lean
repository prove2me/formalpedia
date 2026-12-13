-- Prove2me | Theorems.hex_0e.hex_50.Thm_Davidiuk2026Chores_perm_invariance
-- name    : Davidiuk2026Chores.perm_invariance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:40.723475+00:00
-- url     : https://prove2.me/theorems/0e50014e-257a-55f3-9b35-6835b74ffd3f
-- title:
--   Relabelling agents preserves EFX and PO
-- statement:
--   Applying a permutation to the agents (costs and bundles together) changes neither EFX nor PO.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Section 2, sorting

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem perm_invariance (n mA mB : ℕ) (σ : Equiv.Perm (Fin n)) (α β : Fin n → ℝ)
    (a b : Fin n → ℕ) :
    (IsEFX (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsEFX α β a b) ∧
    (IsPO mA mB (α ∘ σ) (β ∘ σ) (a ∘ σ) (b ∘ σ) ↔ IsPO mA mB α β a b) := by
  sorry

end Davidiuk2026Chores
