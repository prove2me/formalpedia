-- Prove2me | Theorems.hex_17.hex_b4.Thm_SquareMaximality_Windows_internal_component_avoids_endpoints
-- name    : SquareMaximality.Windows.internal_component_avoids_endpoints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:40.562051+00:00
-- url     : https://prove2.me/theorems/17b41607-ea89-5af7-86a9-f450e2c2e04f
-- title:
--   Windows: internal component avoids endpoints
-- statement:
--   The Windows construction uses the internal component avoids endpoints property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L123-L133
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L123-L133

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.internal_component_avoids_endpoints {L a : ℕ} {B : Finset ℕ}
    (ha : a ∈ internalRunStarts L B) :
    0 ∉ intervalComponent L B a ∧ L ∉ intervalComponent L B a := by sorry
