-- Prove2me | Theorems.hex_0e.hex_90.Thm_Sublemma_MO_mo_212332
-- name    : Sublemma.MO.mo_212332
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:15.481988+00:00
-- url     : https://prove2.me/theorems/0e90be33-8264-530c-a7de-5b53b29e0856
-- title:
--   Minimum weight of a partial Latin rectangle with autotopism group C_2 and autoparatopism group S_3
-- statement:
--   # Minimum weight of a partial Latin rectangle with autotopism group C_2 and autoparatopism group S_3
--
--   Source: https://mathoverflow.net/questions/212332
--   -- Credit: @max-otc
--
--   Question: what is the minimum weight (number of non-empty cells) of a partial Latin rectangle
--   with autotopism group isomorphic to `C_2` and autoparatopism group isomorphic to `S_3`?
--
--   Conventions:
--   * A partial Latin rectangle is `L : Fin r → Fin s → Option (Fin n)` (`none` is the empty cell),
--     with each symbol occurring at most once in each row and column. Each row, each column and each
--     symbol occurs at least once.
--   * The weight is the number of non-empty cells.
--   * Let `ι = Fin r ⊕ Fin s ⊕ Fin n` be the disjoint union of the row, column and symbol sets. The
--     cell `(i, j, k)` with `L i j = some k` is encoded as the 3-element subset
--     `{inl i, inr (inl j), inr (inr k)}` of `ι`.
--   * A paratopism is a permutation of `ι` that maps each of the three blocks (rows, columns,
--     symbols) onto a block. It is an autotopism if it maps each block to itself. Both are
--     automorphisms when the set of encoded cells is preserved. These form subgroups of `Perm ι`.
--     Since every row, column and symbol is used, this encoding is faithful.
--   * The claim is that the minimum weight exists. Its value is the answer to the question.
-- source:
--   https://mathoverflow.net/questions/212332

import Mathlib
import Definitions.hex_d5.hex_18.Def_Sublemma_Rem_mo_212332

set_option autoImplicit false

open Problem
open scoped Pointwise

namespace Sublemma.MO
theorem mo_212332 :
    ∃ m : ℕ, IsLeast
      {w : ℕ | ∃ (r s n : ℕ) (L : Fin r → Fin s → Option (Fin n)),
        IsPLR L ∧
        Nonempty (autotopismGroup L ≃* Multiplicative (ZMod 2)) ∧
        Nonempty (autoparatopismGroup L ≃* Equiv.Perm (Fin 3)) ∧
        weight L = w} m := by sorry
end Sublemma.MO
