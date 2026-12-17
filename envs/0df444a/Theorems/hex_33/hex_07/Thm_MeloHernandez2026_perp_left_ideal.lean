-- Prove2me | Theorems.hex_33.hex_07.Thm_MeloHernandez2026_perp_left_ideal
-- name    : MeloHernandez2026.perp_left_ideal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:42:03.629479+00:00
-- url     : https://prove2.me/theorems/3307b839-e6a9-554a-9885-3ec9edb94396
-- title:
--   Section 2: under the compatibility relation, the dual of a left ideal is again a left ideal
-- statement:
--   In an involutive inner product algebra, for a left ideal I, the dual I-perp contains 0, is closed under subtraction and under left multiplication by any a in A.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Section 2, paragraph after equation (1)

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem perp_left_ideal {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (I : Submodule A A) :
    (0 : A) ∈ perp B (I : Set A) ∧
    (∀ x ∈ perp B (I : Set A), ∀ y ∈ perp B (I : Set A), x - y ∈ perp B (I : Set A)) ∧
    ∀ x ∈ perp B (I : Set A), ∀ a : A, a * x ∈ perp B (I : Set A) := by
  sorry

end MeloHernandez2026
