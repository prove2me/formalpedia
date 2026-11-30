-- Prove2me | Theorems.hex_1c.hex_e6.Thm_FacilityIncompatibilities_UniformMatroid_LS_parse_correct
-- name    : FacilityIncompatibilities.UniformMatroid.LS.parse_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:53:10.604702+00:00
-- url     : https://prove2.me/theorems/1ce6a452-a1d0-4fc2-87f7-ff1203b4b14c
-- title:
--   Correctness of the input parser
-- statement:
--   For every encoded instance $E$ (binary word `encode E`), the parser recovers $n$ and $m$, a list of $nm$ client–facility distances and an opening cost, all scaled by one positive integer $L$ (the product of the denominators):
--   $$D(j,i)=L\,|d(j,i)|\quad (j<n,\ i<m),\qquad F_0=L\,|f|.$$
--   This turns the rational instance into an integer one on which the local search runs exactly.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; input encoding (Definitions Encoding)

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem parse_correct (E : EncodedInstance) :
    ∃ L : ℕ, 0 < L ∧
      (parseInput (encode E)).1 = E.n ∧ (parseInput (encode E)).2.1 = E.m ∧
      (parseInput (encode E)).2.2.1.length = E.n * E.m ∧
      (∀ (j : Fin E.n) (i : Fin E.m),
        ((parseInput (encode E)).2.2.1.getD (j.val * E.m + i.val) 0 : ℚ) =
          L * |E.d (Sum.inl j) (Sum.inr i)|) ∧
      ((parseInput (encode E)).2.2.2 : ℚ) = L * |E.f| := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
