-- Prove2me | Theorems.hex_2f.hex_28.Thm_KSumFreeDilatesSharp_mem_append_iff
-- name    : KSumFreeDilatesSharp.mem_append_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:16:27.068253+00:00
-- url     : https://prove2.me/theorems/2f281140-05d6-5e4d-9bf6-d0158a1c5153
-- title:
--   Mem append iff (ARR-2026-57BP7YTQM8956TRP)
-- statement:
--   Formalized theorem `KSumFreeDilatesSharp.mem_append_iff` from **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L286-L305

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.mem_append_iff {α : Type} (z : α) : ∀ (l1 l2 : List α),
    z ∈ l1 ++ l2 ↔ z ∈ l1 ∨ z ∈ l2 := by sorry
