-- Prove2me | Theorems.hex_40.hex_ba.Thm_CityICM_dm_fixed_point
-- name    : CityICM.dm_fixed_point
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:08.704677+00:00
-- url     : https://prove2.me/theorems/40bafc97-9bec-520c-89e0-790d7244ed92
-- title:
--   Fixed points of Davies–Meyer from one inverse query
-- statement:
--   There is a family of algorithms $A_m$, one for each message block $m\in K$, each making at most one query, such that for every cipher $E$ the output $h$ of $A_m^{E,E^{-1}}$ satisfies $E_m(h)+h=h$. ($A_m$ asks for $E_m^{-1}(0)$.)
-- source:
--   Folklore (Miyaguchi–Ohta–Iwata); used in J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Fixed points of Davies–Meyer.** There is an algorithm that, for every message block
`m`, makes one (inverse) query and outputs a chaining value `h` with
`E_m(h) + h = h`, for every cipher `E`. -/
theorem dm_fixed_point {K B : Type} [AddCommGroup B] :
    ∃ A : K → OComp (Query K B) B B, (∀ m, (A m).Bounded 1) ∧
      ∀ (E : Cipher K B) (m : K),
        dm E ((A m).eval (icO E), m) = (A m).eval (icO E) := by
  sorry

end CityICM
