-- Prove2me | Theorems.hex_34.hex_f7.Thm_PaleyCyclotomicSNFCore_t12_gp_cubic_counts
-- name    : PaleyCyclotomicSNFCore.t12_gp_cubic_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T05:38:15.417584+00:00
-- url     : https://prove2.me/theorems/34f7a842-08c7-54c1-9425-f8ad1c649d48
-- title:
--   T12 gp cubic counts (ARR-2026-1EK1080XJY8QASMT)
-- statement:
--   Formalized theorem `PaleyCyclotomicSNFCore.t12_gp_cubic_counts` from **Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra** (`ARR-2026-1EK1080XJY8QASMT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyCyclotomicSNFCore.lean` (`ARR-2026-1EK1080XJY8QASMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra", AIRR.SCIENCE record ARR-2026-1EK1080XJY8QASMT, https://airr.science/papers/ARR-2026-1EK1080XJY8QASMT/ â€” src/lean/PaleyCyclotomicSNFCore.lean#L20-L22

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem PaleyCyclotomicSNFCore.t12_gp_cubic_counts :
    6 + 1 = 7 ∧ 8 + 1 + 3 + 1 = 13 ∧ 13 + 5 + 1 = 19 ∧
    10 + 11 + 9 + 1 = 31 ∧ 25 + 11 + 1 = 37 ∧ 14 + 15 + 13 + 1 = 43 := by sorry
