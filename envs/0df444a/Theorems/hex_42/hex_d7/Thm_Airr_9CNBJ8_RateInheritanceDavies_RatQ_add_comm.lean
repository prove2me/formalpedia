-- Prove2me | Theorems.hex_42.hex_d7.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_add_comm
-- name    : Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:31:21.326726+00:00
-- url     : https://prove2.me/theorems/42d7baf1-e52f-5854-961c-0fa9091f644c
-- title:
--   Add comm (ARR-2025-1D8QJ84MY09CNBJ8)
-- statement:
--   Formalized theorem `Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_comm` from **Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons** (`ARR-2025-1D8QJ84MY09CNBJ8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RateInheritanceDavies.lean` (`ARR-2025-1D8QJ84MY09CNBJ8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons", AIRR.SCIENCE record ARR-2025-1D8QJ84MY09CNBJ8, https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/ — lean/RateInheritanceDavies.lean#L220-L224

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem Airr_9CNBJ8.RateInheritanceDavies.RatQ.add_comm (x y : RatQ) : x + y = y + x := by sorry
