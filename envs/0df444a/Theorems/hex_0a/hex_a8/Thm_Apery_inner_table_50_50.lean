-- Prove2me | Theorems.hex_0a.hex_a8.Thm_Apery_inner_table_50_50
-- name    : Apery.inner_table_50_50
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T19:57:24.365002+00:00
-- url     : https://prove2.me/theorems/0aa89f71-652d-4604-b30c-3e5a8d09caf8
-- title:
--   Inner table pieces 50-50: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 50 to 50 of the 125-piece inner grid on $[3, 20]$, the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_50`...`inPiece_50` of `Apery/Growth/InnerTable.lean`, assembled as a block (the certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_50_50 : ∀ i, 50 ≤ i → i < 51 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
