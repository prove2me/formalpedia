-- Prove2me | Theorems.hex_39.hex_f9.Thm_FranklWang2026_observation_2_4
-- name    : FranklWang2026.observation_2_4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:53:16.306754+00:00
-- url     : https://prove2.me/theorems/39f91cb8-0be7-5dd0-a6ba-8e082fc62eb1
-- title:
--   Observation 2.4: t_2(F) >= 3, and t_2(F) = 3 gives a hole of size 3
-- statement:
--   For a covering 4-wise union family, any two members miss at least 3 points, and if two members miss exactly 3 points then those 3 points form a hole.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Observation 2.4

import Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
import Mathlib

namespace FranklWang2026

open Finset

theorem observation_2_4 {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (hcov : IsCovering F)
    (h4 : IsRUnion 4 F) :
    (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 ≤ Fintype.card α) ∧
      (∀ A ∈ F, ∀ B ∈ F, (A ∪ B).card + 3 = Fintype.card α →
        IsHole F (univ \ (A ∪ B)) ∧ (univ \ (A ∪ B)).card = 3) := by sorry

end FranklWang2026
