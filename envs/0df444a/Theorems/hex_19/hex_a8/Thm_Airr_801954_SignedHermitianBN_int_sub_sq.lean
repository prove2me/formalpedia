-- Prove2me | Theorems.hex_19.hex_a8.Thm_Airr_801954_SignedHermitianBN_int_sub_sq
-- name    : Airr_801954.SignedHermitianBN.int_sub_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:02:51.233636+00:00
-- url     : https://prove2.me/theorems/19a89064-4677-5b9d-89d3-6826bd8567d2
-- title:
--   Int sub sq (ARR-2026-5Q25RX68VD801954)
-- statement:
--   Formalized theorem `Airr_801954.SignedHermitianBN.int_sub_sq` from **Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% Golden-Ratio Corridor, and the Generalized Bloch-Sphere Rank Staircase** (`ARR-2026-5Q25RX68VD801954`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L34-L36

theorem Airr_801954.SignedHermitianBN.int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by sorry
