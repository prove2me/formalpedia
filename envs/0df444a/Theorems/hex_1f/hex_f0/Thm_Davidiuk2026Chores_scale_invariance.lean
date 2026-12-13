-- Prove2me | Theorems.hex_1f.hex_f0.Thm_Davidiuk2026Chores_scale_invariance
-- name    : Davidiuk2026Chores.scale_invariance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:16.478247+00:00
-- url     : https://prove2.me/theorems/1ff0a6b0-4587-5593-9173-467aa62836f2
-- title:
--   Rescaling each agent's costs preserves EFX and PO
-- statement:
--   Multiplying agent i's two costs by the same positive c i changes neither EFX nor PO.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Section 2, normalization

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem scale_invariance (n mA mB : ℕ) (α β c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (a b : Fin n → ℕ) :
    (IsEFX (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsEFX α β a b) ∧
    (IsPO mA mB (fun i => c i * α i) (fun i => c i * β i) a b ↔ IsPO mA mB α β a b) := by
  sorry

end Davidiuk2026Chores
