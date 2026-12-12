-- Prove2me | Theorems.hex_13.hex_ee.Thm_ShapiroKaramataAczelVascGeometry_all_N_karamata_abel_summation_majorization
-- name    : ShapiroKaramataAczelVascGeometry.all_N_karamata_abel_summation_majorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:11:14.929497+00:00
-- url     : https://prove2.me/theorems/13eee661-2873-5a0f-ad5b-daed75041138
-- title:
--   All N karamata abel summation majorization: **Theorem 7** (`all_N_karamata_abel_summation_majorization`):
-- statement:
--   **Theorem 7** (`all_N_karamata_abel_summation_majorization`):
--       Universal all-`N` Karamata (1932) discrete Abel-summation majorization identity and inequality:
--       for any `N : Nat` (sums of length `N + 1`), any slope sequence `c : Nat → Int`, and sequences `x, y : Nat → Int`,
--       (i) `∑_{i=1}^{N+1} c_i*(x_i - y_i) = c_{N+1}*(S_x(N+1) - S_y(N+1)) + ∑_{k=1}^{N} (c_k - c_{k+1})*(S_x(k) - S_y(k))`;
--       (ii) If `c` is nonincreasing (`c_{k+1} ≤ c_k` for `1 ≤ k ≤ N`), all prefix sums satisfy `S_y(k) ≤ S_x(k)`,
--            and total sums agree (`S_x(N+1) = S_y(N+1)`), then `0 ≤ ∑_{i=1}^{N+1} c_i*(x_i - y_i)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.all_N_karamata_abel_summation_majorization` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L295-L331

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.all_N_karamata_abel_summation_majorization (c x y : Nat → Int) (N : Nat) :
    sum1 (fun i => c i * (x i - y i)) (N + 1)
      = c (N + 1) * (sum1 x (N + 1) - sum1 y (N + 1))
        + sum1 (fun k => (c k - c (k + 1)) * (sum1 x k - sum1 y k)) N ∧
    ((∀ k, 1 ≤ k → k ≤ N → c (k + 1) ≤ c k) →
     (∀ k, 1 ≤ k → k ≤ N → sum1 y k ≤ sum1 x k) →
     sum1 x (N + 1) = sum1 y (N + 1) →
     0 ≤ sum1 (fun i => c i * (x i - y i)) (N + 1)) := by sorry
