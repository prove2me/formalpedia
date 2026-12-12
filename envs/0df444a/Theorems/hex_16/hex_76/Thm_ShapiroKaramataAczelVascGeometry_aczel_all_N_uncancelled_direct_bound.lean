-- Prove2me | Theorems.hex_16.hex_76.Thm_ShapiroKaramataAczelVascGeometry_aczel_all_N_uncancelled_direct_bound
-- name    : ShapiroKaramataAczelVascGeometry.aczel_all_N_uncancelled_direct_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:13:01.961911+00:00
-- url     : https://prove2.me/theorems/16766480-0691-54ff-bb98-b9b382b632c6
-- title:
--   Aczel all N uncancelled direct bound: **Theorem 14** (`aczel_all_N_uncancelled_direct_bound`):
-- statement:
--   **Theorem 14** (`aczel_all_N_uncancelled_direct_bound`):
--       Direct uncancelled all-`N` Aczel (1956) inequality over `Int` (handling both `A₂ = 0` and `A₂ > 0`):
--       if `∑ a_i^2 ≤ a₀^2`, then `(a₀^2 - ∑ a_i^2)*(b₀^2 - ∑ b_i^2) ≤ (a₀*b₀ - ∑ a_i*b_i)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.aczel_all_N_uncancelled_direct_bound` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L629-L664

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.aczel_all_N_uncancelled_direct_bound (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    (a₀ ^ 2 - sum1 (fun i => a i ^ 2) N) * (b₀ ^ 2 - sum1 (fun i => b i ^ 2) N)
      ≤ (a₀ * b₀ - sum1 (fun i => a i * b i) N) ^ 2 := by sorry
