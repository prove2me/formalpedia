-- Prove2me | Theorems.hex_29.hex_f6.Thm_QuantumThermomajorization_gpm_coherence_tri_regime_gluing_and_dominance
-- name    : QuantumThermomajorization.gpm_coherence_tri_regime_gluing_and_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:46.99873+00:00
-- url     : https://prove2.me/theorems/29f6af0e-7379-5d44-b720-1a937e4929ec
-- title:
--   Gpm coherence tri regime gluing and dominance: Theorem 12 (Thm 4.1a): Exact continuity and boundary matching of the intermediate
-- statement:
--   Theorem 12 (Thm 4.1a): Exact continuity and boundary matching of the intermediate
--       GPM coherence branch sqrt(g_a*g_b*(g_a - M)*(M - g_b)) / (g_k*(g_a - g_b)) at
--       BOTH thresholds M = H(g_a, g_b) = 2*g_a*g_b/(g_a + g_b) and M = A(g_a, g_b) = (g_a + g_b)/2,
--       plus strict dominance of Regime 2 <= min(M/(2*g_k), sqrt(g_a*g_b)/(2*g_k))!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.gpm_coherence_tri_regime_gluing_and_dominance` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L251-L278

theorem QuantumThermomajorization.gpm_coherence_tri_regime_gluing_and_dominance (ga gb M : Int)
    (hgt : gb < ga) :
    -- At M = H = 2*ga*gb/(ga+gb), cleared (ga - M)*(M - gb) equals ga*gb*(ga - gb)^2 / (ga+gb)^2:
    ((ga + gb) * ga - 2 * ga * gb) * (2 * ga * gb - (ga + gb) * gb)
      = ga * gb * ((ga - gb) * (ga - gb)) ∧
    -- At M = A = (ga + gb)/2, cleared 4*(ga - M)*(M - gb) = (ga - gb)^2:
    (2 * ga - (ga + gb)) * ((ga + gb) - 2 * gb) = (ga - gb) * (ga - gb) ∧
    -- Globally for all M: 4*(ga - M)*(M - gb) <= (ga - gb)^2 (so branch 2 <= G/(2*g_k)):
    (ga - gb) * (ga - gb) - 4 * (ga - M) * (M - gb)
      = (2 * M - (ga + gb)) * (2 * M - (ga + gb)) ∧
    4 * (ga - M) * (M - gb) ≤ (ga - gb) * (ga - gb) ∧
    -- And (M/(2*gk))^2 - (branch 2)^2 >= 0 with exact factorization:
    M * M * ((ga - gb) * (ga - gb)) - 4 * ga * gb * (ga - M) * (M - gb)
      = (M * (ga + gb) - 2 * ga * gb) * (M * (ga + gb) - 2 * ga * gb) ∧
    4 * ga * gb * (ga - M) * (M - gb) ≤ M * M * ((ga - gb) * (ga - gb)) ∧
    0 < ga - gb := by sorry
