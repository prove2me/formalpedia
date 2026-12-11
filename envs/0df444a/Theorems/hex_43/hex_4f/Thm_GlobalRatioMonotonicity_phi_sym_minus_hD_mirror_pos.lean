-- Prove2me | Theorems.hex_43.hex_4f.Thm_GlobalRatioMonotonicity_phi_sym_minus_hD_mirror_pos
-- name    : GlobalRatioMonotonicity.phi_sym_minus_hD_mirror_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:31:17.274731+00:00
-- url     : https://prove2.me/theorems/434f006c-6ea5-58cd-8efa-4589c4b58e87
-- title:
--   Phi sym minus h D mirror pos: 17. Strict positivity of Phi_sym - (19/20) D on the entire mirror box B' (P', Q' <= 8/25)
-- statement:
--   17. Strict positivity of Phi_sym - (19/20) D on the entire mirror box B' (P', Q' <= 8/25).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.phi_sym_minus_hD_mirror_pos` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L229-L240

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.phi_sym_minus_hD_mirror_pos {Pp Qp : Rat}
    (hP0 : 0 ≤ Pp) (hP1 : Pp ≤ 8 / 25) (hQ0 : 0 ≤ Qp) (hQ1 : Qp ≤ 8 / 25) :
    7 / 100 < phiSym (1 - Pp) (1 - Qp) - (19 / 20 : Rat) * dPoly (1 - Pp) (1 - Qp) := by sorry
