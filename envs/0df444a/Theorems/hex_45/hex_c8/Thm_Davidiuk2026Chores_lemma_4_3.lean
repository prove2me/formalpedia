-- Prove2me | Theorems.hex_45.hex_c8.Thm_Davidiuk2026Chores_lemma_4_3
-- name    : Davidiuk2026Chores.lemma_4_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:43.686723+00:00
-- url     : https://prove2.me/theorems/45c88078-2a76-5304-8f37-4ada6c0b4a1b
-- title:
--   Lemma 4.3 (crossing lemma)
-- statement:
--   For pivot t ≥ 2 (1-based) with r t ≥ 1 and k < floor(mB/t): if W(t, k) is proper and W(t, k + 1) is not, then W(t, k) is EFX.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.3

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_3 (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (ht : 1 ≤ t.val) (hρ : 1 ≤ r t) (k : ℕ) (hk : k < mB / (t.val + 1))
    (hX : WProper r mA mB t k) (hX' : ¬ WProper r mA mB t (k + 1)) :
    IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  sorry

end Davidiuk2026Chores
