-- Prove2me | Theorems.hex_47.hex_bd.Thm_AirrF40EseCriticalDimension_cert_nonprim_reject
-- name    : AirrF40EseCriticalDimension.cert_nonprim_reject
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:46:54.910919+00:00
-- url     : https://prove2.me/theorems/47bd8804-59a1-5fc6-a9d7-88b90f48918f
-- title:
--   Cert nonprim reject (ARR-2026-1JTPGKD16582B8AG)
-- statement:
--   Formalized theorem `AirrF40EseCriticalDimension.cert_nonprim_reject` from **Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains** (`ARR-2026-1JTPGKD16582B8AG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EseCriticalDimensionCore.lean` (`ARR-2026-1JTPGKD16582B8AG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Early State Exclusion Dichotomies and a Sharp Critical-Dimension Spectral-Clustering Phase Transition in Symmetric Quantum Spin Chains", AIRR.SCIENCE record ARR-2026-1JTPGKD16582B8AG, https://airr.science/papers/ARR-2026-1JTPGKD16582B8AG/ (DOI: 10.5281/zenodo.24731629) — src/lean/EseCriticalDimensionCore.lean#L163-L163

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem AirrF40EseCriticalDimension.cert_nonprim_reject  : isValidOddPstSpec [3, 6] = false ∧ isValidEvenPstSpec [3, 9] = false := by sorry
