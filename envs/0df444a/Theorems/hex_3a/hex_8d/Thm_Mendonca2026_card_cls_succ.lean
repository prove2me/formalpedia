-- Prove2me | Theorems.hex_3a.hex_8d.Thm_Mendonca2026_card_cls_succ
-- name    : Mendonca2026.card_cls_succ
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:11:33.563639+00:00
-- url     : https://prove2.me/theorems/3a8dbe68-84bb-5f92-921f-851b6a7ef8df
-- title:
--   The number of classes satisfies |Cls(N+1)| = 2 multichoose(|Cls(N)|, q)
-- statement:
--   For every q and N, the number of classes of depth N + 1 is twice the number of q-element multisets of classes of depth N.
-- source:
--   J. R. G. Mendonça, Euler zigzag numbers in symmetry-reduced min-plus evaluation trees, arXiv:2612.25142 (2026), Section 2 (orbit count)

import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
import Mathlib

namespace Mendonca2026

theorem card_cls_succ (q N : ℕ) :
    Fintype.card (Cls q (N + 1)) = 2 * (Fintype.card (Cls q N)).multichoose q := by
  sorry

end Mendonca2026
