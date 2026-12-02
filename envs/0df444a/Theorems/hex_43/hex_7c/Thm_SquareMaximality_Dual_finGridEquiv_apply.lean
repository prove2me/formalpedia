-- Prove2me | Theorems.hex_43.hex_7c.Thm_SquareMaximality_Dual_finGridEquiv_apply
-- name    : SquareMaximality.Dual.finGridEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:19.608013+00:00
-- url     : https://prove2.me/theorems/437c5959-eaea-5ef6-a957-769470e041a2
-- title:
--   Dual: fin Grid Equiv apply
-- statement:
--   The Dual construction uses the fin Grid Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L34-L35
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L34-L35

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.finGridEquiv_apply (R S : ℕ) (p : Fin (R + 1) × Fin (S + 1)) :
    (finGridEquiv R S p).1 = finPoint p := by sorry

attribute [defeq] SquareMaximality.Dual.finGridEquiv_apply
