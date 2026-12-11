-- Prove2me | Theorems.hex_36.hex_45.Thm_QuantumCloningEstimation_univ_1_plus_m_asymmetric_discriminant
-- name    : QuantumCloningEstimation.univ_1_plus_m_asymmetric_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:41.507104+00:00
-- url     : https://prove2.me/theorems/3645da57-db11-5b25-a22e-fa0356c4df78
-- title:
--   Univ 1 plus m asymmetric discriminant: Theorem 3 (Cor 2.1): Exact 1 -> (1 + m) asymmetric universal cloning quadratic
-- statement:
--   Theorem 3 (Cor 2.1): Exact 1 -> (1 + m) asymmetric universal cloning quadratic
--       discriminant identity (d*w + d + m - 1)^2 - 4*(d - 1)*(d + m)*w
--       = (d*w - (d + m - 1))^2 + 4*m*w > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.univ_1_plus_m_asymmetric_discriminant` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L67-L79

theorem QuantumCloningEstimation.univ_1_plus_m_asymmetric_discriminant (d m w : Int)
    (hm : 1 ≤ m) (hw : 0 < w) :
    let a := d * w - (d + m - 1)
    0 < a * a + 4 * m * w ∧
    (d * w + d + m - 1) * (d * w + d + m - 1) - 4 * (d - 1) * (d + m) * w
      = a * a + 4 * m * w := by sorry
