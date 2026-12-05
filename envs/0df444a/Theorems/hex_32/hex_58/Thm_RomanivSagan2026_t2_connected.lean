-- Prove2me | Theorems.hex_32.hex_58.Thm_RomanivSagan2026_t2_connected
-- name    : RomanivSagan2026.t2_connected
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:50:34.466173+00:00
-- url     : https://prove2.me/theorems/325854df-3c72-5b3e-8a8d-66ff6bd718b5
-- title:
--   Lemma 1, second statement: E(R) = {0,1} gives U_reg(T_2) = S_reg(T_2)
-- statement:
--   If the only idempotents of $R$ are $0$ and $1$, an upper triangular $2\times2$ matrix is unit-regular in $T_2(R)$ iff it is strongly regular in $T_2(R)$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Lemma 1 (second sentence)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem t2_connected {R : Type*} [Ring R] (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ IsStronglyRegularT2 A := by sorry

end RomanivSagan2026
