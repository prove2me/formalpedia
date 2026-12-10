-- Prove2me | Theorems.hex_18.hex_e9.Thm_AirrF40EseCriticalDimension_even_critical_dimension_phase_transition
-- name    : AirrF40EseCriticalDimension.even_critical_dimension_phase_transition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:45:29.690347+00:00
-- url     : https://prove2.me/theorems/18e9d06d-df5a-55e6-aedf-ad453c9695db
-- title:
--   Even critical dimension phase transition: Exact critical-dimension dichotomy for EVEN chains `n = 2*m` (`m >= 2`) with `nu1 = 1`:
-- statement:
--   Exact critical-dimension dichotomy for EVEN chains `n = 2*m` (`m >= 2`) with `nu1 = 1`:
--       exponent gap `2*(m - 1) - (m + 1) > 0 <-> m >= 4` (`n >= 8`), balanced at `m = 3` (`n = 6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF40EseCriticalDimension.even_critical_dimension_phase_transition` from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L83-L87

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.even_critical_dimension_phase_transition (m : Nat) (hm : m ≥ 2) :
    (2 * (m - 1) > m + 1 ↔ m ≥ 4) ∧ (2 * (m - 1) = m + 1 ↔ m = 3) := by sorry
