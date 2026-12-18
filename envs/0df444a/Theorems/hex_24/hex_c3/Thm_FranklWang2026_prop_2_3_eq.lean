-- Prove2me | Theorems.hex_24.hex_c3.Thm_FranklWang2026_prop_2_3_eq
-- name    : FranklWang2026.prop_2_3_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:53:37.902064+00:00
-- url     : https://prove2.me/theorems/24c38074-248d-5ace-934f-a33529c6c419
-- title:
--   Proposition 2.3, equality case
-- statement:
--   Assuming Theorem 2.1, for a covering 4-wise union downset with a hole of size 3, delta(F) = 2^(n-5) holds exactly when F = B_Z for some 5-set Z.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Proposition 2.3

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem prop_2_3_eq {α : Type*} [Fintype α] [DecidableEq α] (H21 : CitedThm21 α) (F : Finset (Finset α))
    (hcov : IsCovering F) (h4 : IsRUnion 4 F) (hd : IsDownset F) (H : Finset α)
    (hH : IsHole F H) (h3 : H.card = 3) :
    (minDeg F : ℝ) = (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) ↔
      ∃ Z : Finset α, Z.card = 5 ∧ F = braceDaykin Z := by sorry

end FranklWang2026
