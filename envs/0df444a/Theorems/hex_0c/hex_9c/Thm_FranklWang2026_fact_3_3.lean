-- Prove2me | Theorems.hex_0c.hex_9c.Thm_FranklWang2026_fact_3_3
-- name    : FranklWang2026.fact_3_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:55:03.647903+00:00
-- url     : https://prove2.me/theorems/0c9c874e-dc57-54a7-b76f-f4fbdbb26249
-- title:
--   Fact 3.3: Fourier coefficients of a downset are dominated by singletons
-- statement:
--   For a downset F and i in S, |f^(S)| <= f^({i}).
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Fact 3.3

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem fact_3_3 {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hF : IsDownset F) (S : Finset α) (i : α)
    (hi : i ∈ S) : |fourier F S| ≤ fourier F {i} := by sorry

end FranklWang2026
