-- Prove2me | Theorems.hex_18.hex_ef.Thm_AlonTarsiOhbaExtremal_ceil_half_cancel
-- name    : AlonTarsiOhbaExtremal.ceil_half_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:43:41.161315+00:00
-- url     : https://prove2.me/theorems/18ef420d-ca48-5523-b86e-03ee819aef5e
-- title:
--   Ceil half cancel: Exact cancellation identity turning Lemma `lem:halfdeg` on M^+(m_1,...,m_chi)
-- statement:
--   Exact cancellation identity turning Lemma `lem:halfdeg` on M^+(m_1,...,m_chi)
--       into the sharp floor-half bound: ceil((x+1)/2) - 1 = floor(x/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.ceil_half_cancel` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L19-L22

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.ceil_half_cancel (x : Nat) : (x + 2) / 2 - 1 = x / 2 := by sorry
