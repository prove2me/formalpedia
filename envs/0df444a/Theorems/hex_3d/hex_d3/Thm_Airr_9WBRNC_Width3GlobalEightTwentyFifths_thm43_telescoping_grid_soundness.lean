-- Prove2me | Theorems.hex_3d.hex_d3.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm43_telescoping_grid_soundness
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm43_telescoping_grid_soundness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:18.259509+00:00
-- url     : https://prove2.me/theorems/3dd3e04d-1cec-5d7c-8ca9-77f19b771fe0
-- title:
--   Thm43 telescoping grid soundness (ARR-2026-58BVT92STC9WBRNC)
-- statement:
--   Formalized theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm43_telescoping_grid_soundness` from **Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, and Guard-Free Concavity Endpoints** (`ARR-2026-58BVT92STC9WBRNC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L858-L878

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm43_telescoping_grid_soundness
    (F1 : Int → Int) (F2 : Int → Prop) (A_min S : Int)
    (hmono : ∀ x y, x ≤ y → F1 x ≤ F1 y)
    (hconc : ∀ B1 B2 B, B1 ≤ B → B ≤ B2 → F2 B1 → F2 B2 → F2 B)
    (g : Nat → Int) (hg : ∀ k, g k ≤ g (k + 1)) (K : Nat)
    (htop : 0 < F1 (g K))
    (hba : A_min ≤ g 0 → F2 (S - g 0))
    (hbb : A_min ≤ g K → F2 (S - A_min))
    (hstep : ∀ k, k < K → A_min ≤ g (k + 1) → F1 (g k) ≤ 0 → F2 (S - g (k + 1)))
    (A : Int) (hmin : A_min ≤ A) :
    0 < F1 A ∨ F2 (S - A) := by sorry
