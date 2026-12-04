-- Prove2me | Theorems.hex_3c.hex_de.Thm_OAI_PiExponent_mem_natWeightedSimplex
-- name    : OAI.PiExponent.mem_natWeightedSimplex
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:55:45.616582+00:00
-- url     : https://prove2.me/theorems/3cdef9dd-db7d-565c-9ea8-c351c27d062a
-- title:
--   Membership in a simplex with integral weights
-- statement:
--   For positive integer weights $w_1,\ldots,w_d$, a nonnegative integral vector $a$ belongs to the finite weighted simplex of budget $N$ exactly when $\sum_i w_i a_i\le N$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/SimplexCounting.lean#L14-L27

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem OAI.PiExponent.mem_natWeightedSimplex {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ i, 0 < w i) {N : ℕ} {a : Fin d → ℕ} :
    a ∈ natWeightedSimplex w N ↔ ∑ i, w i * a i ≤ N := by sorry
