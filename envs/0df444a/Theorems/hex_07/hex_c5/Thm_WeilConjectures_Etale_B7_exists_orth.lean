-- Prove2me | Theorems.hex_07.hex_c5.Thm_WeilConjectures_Etale_B7_exists_orth
-- name    : WeilConjectures.Etale.B7.exists_orth
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:08.50517+00:00
-- url     : https://prove2.me/theorems/07c52f04-5fae-5b70-8caf-02dd6166c8c1
-- title:
--   Complete orthogonal idempotents from idempotents generating the unit ideal
-- statement:
--   Let $S$ be a commutative ring and $(f_i)_{i\in\iota}$ a finite family of idempotents generating the unit ideal. There is a complete family of orthogonal idempotents $(g_i)$ with $g_i(1-f_i)=0$ for all $i$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Polynomial TensorProduct
universe u
variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

theorem WeilConjectures.Etale.B7.exists_orth {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι] (f : ι → S)
    (hf : ∀ i, IsIdempotentElem (f i)) (hspan : Ideal.span (Set.range f) = ⊤) :
    ∃ g : ι → S, CompleteOrthogonalIdempotents g ∧ ∀ i, g i * (1 - f i) = 0 := by sorry
