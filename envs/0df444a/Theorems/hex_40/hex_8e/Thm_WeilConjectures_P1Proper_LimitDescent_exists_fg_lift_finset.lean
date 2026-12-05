-- Prove2me | Theorems.hex_40.hex_8e.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_lift_finset
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_lift_finset
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:01.624874+00:00
-- url     : https://prove2.me/theorems/408e2b2d-0061-5b1d-96c0-5e8d49803271
-- title:
--   Finitely many elements of a tensor product come from a finitely generated subalgebra
-- statement:
--   Finitely many $y_i\in R\otimes_{R_0}B$ are images of elements of $R\otimes_{R_0}T$ for one finitely generated $T\subseteq B$ containing a given $T_0$.
-- source:
--   Auxiliary lemma of this formalization (limits of algebras, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.LimitDescent
open TensorProduct
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]
  {R : Type u} [CommRing R] [Algebra R₀ R]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_lift_finset {T₀ : Subalgebra R₀ B} (hT₀ : T₀.FG) {ι : Type*} (s : Finset ι)
    (y : ι → R ⊗[R₀] B) :
    ∃ (T : Subalgebra R₀ B) (_ : T₀ ≤ T), T.FG ∧ ∀ i ∈ s, ∃ x : R ⊗[R₀] T,
      rmap (R := R) T.val x = y i := by sorry
