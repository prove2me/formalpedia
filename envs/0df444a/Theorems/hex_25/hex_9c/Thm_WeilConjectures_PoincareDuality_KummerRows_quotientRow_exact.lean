-- Prove2me | Theorems.hex_25.hex_9c.Thm_WeilConjectures_PoincareDuality_KummerRows_quotientRow_exact
-- name    : WeilConjectures.PoincareDuality.KummerRows.quotientRow_exact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:57:08.912075+00:00
-- url     : https://prove2.me/theorems/259cbbc6-9fca-5c43-8fe4-5e90c8e8f670
-- title:
--   The quotient row is short exact
-- statement:
--   If $S$ is short exact and multiplication by $n$ on $S_3$ is a monomorphism, the quotient row is short exact.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_c6.Def_WeilConjectures_PoincareDuality_CurveDualityKummerRows

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.KummerRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
variable {C : Type*} [Category* C] [Abelian C]
variable (S : ShortComplex C) (n : ℕ)

theorem WeilConjectures.PoincareDuality.KummerRows.quotientRow_exact (hS : S.ShortExact) [Mono (scalar n S.X₃)] :
    (quotientRow S n).ShortExact := by sorry
