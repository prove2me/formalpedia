-- Prove2me | Theorems.hex_1b.hex_ee.Thm_MeloHernandez2026_hat_selfadj_idem
-- name    : MeloHernandez2026.hat_selfadj_idem
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:35:56.717881+00:00
-- url     : https://prove2.me/theorems/1beedd57-749d-548f-9ab8-24e16aa66827
-- title:
--   Section 3.1: for a subgroup H with |H| invertible, the element |H|^(-1) sum_(h in H) h is a self-adjoint idempotent of RG
-- statement:
--   For a finite group G, a subgroup H and u in R with u |H| = 1, hat(H) = u sum over h in H of h satisfies hat(H)^2 = hat(H) and hat(H)* = hat(H).
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Section 3.1 and proof of Proposition 3

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem hat_selfadj_idem {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (u : R) (hu : u * (Nat.card H : R) = 1) :
    hat H u * hat H u = hat H u ∧ gStar (hat H u) = hat H u := by
  sorry

end MeloHernandez2026
