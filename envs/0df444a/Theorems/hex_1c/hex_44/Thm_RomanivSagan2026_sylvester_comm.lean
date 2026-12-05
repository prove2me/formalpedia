-- Prove2me | Theorems.hex_1c.hex_44.Thm_RomanivSagan2026_sylvester_comm
-- name    : RomanivSagan2026.sylvester_comm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:50:55.818911+00:00
-- url     : https://prove2.me/theorems/1c4423b8-9468-55a0-86ec-c0db0b3068c1
-- title:
--   Theorem 4 as printed, for commutative R
-- statement:
--   For a commutative ring, the printed Sylvester criterion holds: $A\in\mathrm{SClear}_{ur}(T_2(R))$ iff $a=e_1v_1+u_1$, $d=e_2v_2+u_2$ and some $y$ with $(1-e_1)y(1-e_2)=0$ solves $ay-yd=e_1v_1b-b\,e_2v_2$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Theorem 4 (printed form, commutative case)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem sylvester_comm {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hA : IsUpper A) :
    IsSClearURT2 A ↔ ∃ e₁ e₂ v₁ v₂ u₁ u₂ y : R,
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧ IsUnit v₁ ∧ IsUnit v₂ ∧
      IsUnit u₁ ∧ IsUnit u₂ ∧
      A 0 0 = e₁ * v₁ + u₁ ∧ A 1 1 = e₂ * v₂ + u₂ ∧
      e₁ * v₁ * u₁ = u₁ * (e₁ * v₁) ∧ e₂ * v₂ * u₂ = u₂ * (e₂ * v₂) ∧
      (1 - e₁) * y * (1 - e₂) = 0 ∧
      A 0 0 * y - y * A 1 1 = e₁ * v₁ * A 0 1 - A 0 1 * (e₂ * v₂) := by sorry

end RomanivSagan2026
