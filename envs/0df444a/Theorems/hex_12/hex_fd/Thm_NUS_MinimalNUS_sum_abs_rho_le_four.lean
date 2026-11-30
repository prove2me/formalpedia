-- Prove2me | Theorems.hex_12.hex_fd.Thm_NUS_MinimalNUS_sum_abs_rho_le_four
-- name    : NUS.MinimalNUS.sum_abs_rho_le_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:28:28.602194+00:00
-- url     : https://prove2.me/theorems/12fd16c5-19dc-574e-8eee-be3fa6a552ce
-- title:
--   Minimal NUS: sum abs rho le four
-- statement:
--   The Minimal NUS construction uses the sum abs rho le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L411-L421
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L411-L421

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.sum_abs_rho_le_four {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (t : Sym2 (Fin n)) : ∑ i, |S.rho P t i| ≤ 4 := by sorry
