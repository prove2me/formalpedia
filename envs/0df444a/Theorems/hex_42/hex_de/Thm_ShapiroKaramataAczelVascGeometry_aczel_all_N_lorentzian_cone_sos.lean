-- Prove2me | Theorems.hex_42.hex_de.Thm_ShapiroKaramataAczelVascGeometry_aczel_all_N_lorentzian_cone_sos
-- name    : ShapiroKaramataAczelVascGeometry.aczel_all_N_lorentzian_cone_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:56.530208+00:00
-- url     : https://prove2.me/theorems/42de63fb-8856-5494-a903-cf2e7486395a
-- title:
--   Aczel all N lorentzian cone sos: **Theorem 13** (`aczel_all_N_lorentzian_cone_sos`):
-- statement:
--   **Theorem 13** (`aczel_all_N_lorentzian_cone_sos`):
--       Universal all-`N` Aczel (1956) Lorentzian-cone exact cleared SOS identity and future-cone
--       sign preservation: setting `A₂ = ∑ a_i^2`, `B₂ = ∑ b_i^2`, `AB = ∑ a_i*b_i`,
--       (i) `A₂ * ((a₀*b₀ - AB)^2 - (a₀^2 - A₂)*(b₀^2 - B₂))
--            = (b₀*A₂ - a₀*AB)^2 + (a₀^2 - A₂) * ∑_{i < j} (a_i*b_j - a_j*b_i)^2 ≥ 0`
--           whenever `A₂ ≤ a₀^2`;
--       (ii) Future-cone unsquared sign: if `0 ≤ a₀`, `0 ≤ b₀`, `A₂ ≤ a₀^2`, `B₂ ≤ b₀^2`,
--            then `AB ≤ a₀*b₀` (certifying `0 ≤ a₀*b₀ - AB`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.aczel_all_N_lorentzian_cone_sos` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L577-L627

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.aczel_all_N_lorentzian_cone_sos (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    let A₂ := sum1 (fun i => a i ^ 2) N;
    let B₂ := sum1 (fun i => b i ^ 2) N;
    let AB := sum1 (fun i => a i * b i) N;
    A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂))
      = (b₀ * A₂ - a₀ * AB) ^ 2 + (a₀ ^ 2 - A₂) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N ∧
    0 ≤ A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂)) ∧
    (0 ≤ a₀ → 0 ≤ b₀ → B₂ ≤ b₀ ^ 2 → AB ≤ a₀ * b₀) := by sorry
