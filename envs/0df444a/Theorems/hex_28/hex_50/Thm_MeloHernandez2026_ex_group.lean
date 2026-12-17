-- Prove2me | Theorems.hex_28.hex_50.Thm_MeloHernandez2026_ex_group
-- name    : MeloHernandez2026.ex_group
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:44:05.332064+00:00
-- url     : https://prove2.me/theorems/28507839-2d65-5eaf-a0c1-7a90da5c767a
-- title:
--   Example 2: RG with the classical involution and the classical inner product is an involutive inner product algebra
-- statement:
--   For a commutative ring R and a finite group G, RG with (sum a_g g)* = sum a_g g^(-1) and <sum a_g g, sum b_h h> = sum a_g b_g satisfies Definition 4.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Example 2

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem ex_group (R : Type*) [CommRing R] (G : Type*) [Group G] [Fintype G] :
    IsIIPA (gStar : MonoidAlgebra R G → MonoidAlgebra R G) (gInner R G) := by
  sorry

end MeloHernandez2026
