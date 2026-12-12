-- Prove2me | Theorems.hex_07.hex_64.Thm_ConvexBodyAffineGeometry_john_asymmetric_containment_deficit_list
-- name    : ConvexBodyAffineGeometry.john_asymmetric_containment_deficit_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:39:48.626114+00:00
-- url     : https://prove2.me/theorems/07643582-6cc7-5ee3-a9b6-fb3941910acb
-- title:
--   John asymmetric containment deficit list: Theorem 2.1(a2): Structural list induction proving the exact asymmetric John d-containment
-- statement:
--   Theorem 2.1(a2): Structural list induction proving the exact asymmetric John d-containment
--       deficit identity r*(S*sum(c_i) - r) = sum(c_i*(S - t_i)*(r + t_i)) >= 0 whenever
--       c_i >= 0, t_i <= S, -r <= t_i, sum(c_i*t_i) = 0, and sum(c_i*t_i^2) = r^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.john_asymmetric_containment_deficit_list` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L59-L94

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.john_asymmetric_containment_deficit_list
    (S r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -r ≤ p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * wsum pts (fun _ => 1) - r) = wsum pts (fun p => (S - p.2) * (r + p.2)) ∧
    0 ≤ r * (S * wsum pts (fun _ => 1) - r) := by sorry
