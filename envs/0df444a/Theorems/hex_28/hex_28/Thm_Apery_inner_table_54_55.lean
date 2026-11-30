-- Prove2me | Theorems.hex_28.hex_28.Thm_Apery_inner_table_54_55
-- name    : Apery.inner_table_54_55
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T20:14:59.069046+00:00
-- url     : https://prove2.me/theorems/2828656d-66e6-4833-8a5b-34c1fa4b9505
-- title:
--   Inner table pieces 54-55: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 54 to 55 of the 125-piece inner grid on $[3, 20]$, the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_54`...`inPiece_55` of `Apery/Growth/InnerTable.lean`, assembled as a block (the certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_54_55 : ∀ i, 54 ≤ i → i < 56 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
