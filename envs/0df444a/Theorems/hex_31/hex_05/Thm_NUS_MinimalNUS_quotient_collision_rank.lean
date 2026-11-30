-- Prove2me | Theorems.hex_31.hex_05.Thm_NUS_MinimalNUS_quotient_collision_rank
-- name    : NUS.MinimalNUS.quotient_collision_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:18.521754+00:00
-- url     : https://prove2.me/theorems/31059005-18c8-41eb-88b7-e778b3fc4bdb
-- title:
--   Minimal NUS: quotient collision rank
-- statement:
--   The Minimal NUS construction uses the quotient collision rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L219-L266
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/FinalDeterminant.lean#L219-L266

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
set_option autoImplicit false
open NUS
open Finset Matrix

theorem NUS.MinimalNUS.quotient_collision_rank {p n K : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (Q : Submodule ℤ (Fin n → ℤ)) (hQ : Q ≤ S.colLat P)
    (hQr : Module.finrank ℤ Q = n - K)
    (b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q)) :
    Module.finrank ℤ (Submodule.span ℤ
      (Set.range fun t => Submodule.Quotient.mk (S.rho P t) :
        Set ((Fin n → ℤ) ⧸ Q))) = K - 1 := by sorry
