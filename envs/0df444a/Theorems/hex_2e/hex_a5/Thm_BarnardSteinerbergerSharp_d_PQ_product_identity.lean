-- Prove2me | Theorems.hex_2e.hex_a5.Thm_BarnardSteinerbergerSharp_d_PQ_product_identity
-- name    : BarnardSteinerbergerSharp.d_PQ_product_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:45:28.689396+00:00
-- url     : https://prove2.me/theorems/2ea5fdfa-243d-54c1-9a39-ffce19fa5829
-- title:
--   D PQ product identity
-- statement:
--   Exact identity for dP = dQ - 1/sqrt(2) and P = Q - t/sqrt(2) -> cross-term expansion: dP*Q + P*dQ = 2*Q*dQ - inv_s2*Q - (t*inv_s2)*dQ
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BarnardSteinerbergerSharp.d_PQ_product_identity` from `src/lean/BarnardSteinerbergerSharp.lean` (`ARR-2026-1SQ7QGZEHW9VC8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Resolution of Barnard-Steinerberger's L^1-L^2 Autocorrelation Inequality: Coupled Delay-Differential Extremizer, Global Optimality, and Uniqueness", AIRR.SCIENCE record ARR-2026-1SQ7QGZEHW9VC8EY, https://airr.science/papers/ARR-2026-1SQ7QGZEHW9VC8EY/ (DOI: 10.5281/zenodo.24993306) — src/lean/BarnardSteinerbergerSharp.lean#L387-L392

theorem BarnardSteinerbergerSharp.d_PQ_product_identity (Q dQ inv_s2 t : Int) :
    (dQ - inv_s2) * Q + (Q - t * inv_s2) * dQ =
      2 * (Q * dQ) - inv_s2 * Q - t * inv_s2 * dQ := by sorry
