-- Prove2me | Theorems.hex_07.hex_92.Thm_Apery_inner_table_60_65
-- name    : Apery.inner_table_60_65
-- status  : Proved
-- author  : @tomasz
-- created : 2026-10-12T17:46:05.421542+00:00
-- url     : https://prove2.me/theorems/07928a76-3439-4f0b-92fe-c8892e88fe61
-- title:
--   Inner table pieces 60-65: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ on $t_i \le x < t_{i+1}$
-- statement:
--   On the pieces 60 to 65 of the 125-piece inner grid on $[3, 20]$ (the zeros of the fractional parts $\{x\}$, $\{\alpha x\}$, $\{2\lambda x\}$, concatenated), the continuous inner profile agrees with the affine table: $E_{\mathrm{in}}(x, k_i) = g_{\mathrm{in},i}(x)$ for $t_i \le x < t_{i+1}$. These are the generated lemmas `inPiece_60`...`inPiece_65` of `Apery/Growth/InnerTable.lean`, assembled as a block (the 125-piece certificate is split into size-limited blocks for the platform compile budget). **Formalization Note** `tIn`, `kIn`, `gIn`, `Ein` are the platform definitions.
-- source:
--   https://github.com/mo271/Zeta5/blob/7fe736760f4b96bfdb4334b68e3b3124ecbe10b0/Apery/Growth/InnerTable.lean

import Mathlib
import Definitions.hex_a4.hex_c6.Def_Zeta5_SourceGrowthTables

open Finset

namespace Apery

theorem inner_table_60_65 : ∀ i, 60 ≤ i → i < 66 → ∀ x ∈ Set.Ico (tIn i) (tIn (i + 1)), Ein x (kIn i) = gIn i x := by
  sorry

end Apery
