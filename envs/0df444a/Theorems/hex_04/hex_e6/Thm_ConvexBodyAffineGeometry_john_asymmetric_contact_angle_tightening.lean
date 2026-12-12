-- Prove2me | Theorems.hex_04.hex_e6.Thm_ConvexBodyAffineGeometry_john_asymmetric_contact_angle_tightening
-- name    : ConvexBodyAffineGeometry.john_asymmetric_contact_angle_tightening
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:39:57.256187+00:00
-- url     : https://prove2.me/theorems/04e6b587-a619-54db-a87b-37b2b07fc053
-- title:
--   John asymmetric contact angle tightening: Theorem 2.1(a3): Structural list induction proving the tightened asymmetric John radius ceiling
-- statement:
--   Theorem 2.1(a3): Structural list induction proving the tightened asymmetric John radius ceiling
--       r*(S*mu*sum(c_i) - S*r) = sum(c_i*(S - t_i)*(mu*r + S*t_i)) >= 0 when S*t_i >= -mu*r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.john_asymmetric_contact_angle_tightening` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L96-L136

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.john_asymmetric_contact_angle_tightening
    (S mu r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -(mu * r) ≤ S * p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * mu * wsum pts (fun _ => 1) - S * r)
      = wsum pts (fun p => (S - p.2) * (mu * r + S * p.2)) ∧
    0 ≤ r * (S * mu * wsum pts (fun _ => 1) - S * r) := by sorry
