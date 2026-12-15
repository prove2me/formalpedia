-- Prove2me | Theorems.hex_03.hex_16.Thm_Davidiuk2026Chores_lemma_4_4_final
-- name    : Davidiuk2026Chores.lemma_4_4_final
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:04:35.094195+00:00
-- url     : https://prove2.me/theorems/0316265e-5a88-550e-b6f1-b56f70412522
-- title:
--   Lemma 4.4: the proper final endpoint is EFX
-- statement:
--   If the final endpoint W(n, floor(mB/n)) is proper and r n ≥ 1, it is EFX.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.4, outcome 3

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_4_final (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hlast : t.val + 1 = n) :
    IsEFX (fun _ => 1) r (avec r mA mB t (mB / (t.val + 1))) (bvec mB t (mB / (t.val + 1))) := by
  sorry

end Davidiuk2026Chores
