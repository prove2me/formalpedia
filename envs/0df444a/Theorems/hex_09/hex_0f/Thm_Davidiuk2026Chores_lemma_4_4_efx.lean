-- Prove2me | Theorems.hex_09.hex_0f.Thm_Davidiuk2026Chores_lemma_4_4_efx
-- name    : Davidiuk2026Chores.lemma_4_4_efx
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:57.526678+00:00
-- url     : https://prove2.me/theorems/090f0f76-c831-5b24-bf1a-f974e1ee8717
-- title:
--   Lemma 4.4: a proper segment endpoint with a_t ≥ r_t is EFX
-- statement:
--   If the endpoint W(t, floor(mB/t)) is proper, r t ≥ 1 and the pivot's A count is at least r t, the endpoint is EFX.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Lemma 4.4, outcome 1

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem lemma_4_4_efx (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hat : r t ≤ avec r mA mB t (mB / (t.val + 1)) t) :
    IsEFX (fun _ => 1) r (avec r mA mB t (mB / (t.val + 1))) (bvec mB t (mB / (t.val + 1))) := by
  sorry

end Davidiuk2026Chores
