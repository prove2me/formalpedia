-- Prove2me | Theorems.hex_10.hex_10.Thm_ShapiroKaramataAczelVascGeometry_popoviciu_incremental_amgm_n4_sos
-- name    : ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n4_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:08.076168+00:00
-- url     : https://prove2.me/theorems/10109202-099e-564e-9c09-1a0fcec7dbb3
-- title:
--   Popoviciu incremental amgm n4 sos: **Theorem 21** (`popoviciu_incremental_amgm_n4_sos`):
-- statement:
--   **Theorem 21** (`popoviciu_incremental_amgm_n4_sos`):
--       Exact Popoviciu (1956) `n = 4` multiplicative incremental AM-GM tower identity
--       (`(A₄/G₄)^4 ≥ (A₃/G₃)^3`, writing `S = a + b + c`):
--       `27*(S + d)^4 - 256*S^3*d = (S - 3*d)^2 * (27*S^2 + 14*S*d + 3*d^2) ≥ 0`,
--       with exact biconditional equality iff `S = 3*d` for `S, d > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n4_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L886-L913

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n4_sos (S d : Int) (hS : 0 < S) (hd : 0 < d) :
    27 * (S + d) ^ 4 - 256 * S ^ 3 * d = (S - 3 * d) ^ 2 * (27 * S ^ 2 + 14 * S * d + 3 * d ^ 2) ∧
    256 * S ^ 3 * d ≤ 27 * (S + d) ^ 4 ∧
    (27 * (S + d) ^ 4 = 256 * S ^ 3 * d ↔ S = 3 * d) := by sorry
