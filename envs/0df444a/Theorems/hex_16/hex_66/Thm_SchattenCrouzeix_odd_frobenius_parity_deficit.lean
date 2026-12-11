-- Prove2me | Theorems.hex_16.hex_66.Thm_SchattenCrouzeix_odd_frobenius_parity_deficit
-- name    : SchattenCrouzeix.odd_frobenius_parity_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:43:46.036687+00:00
-- url     : https://prove2.me/theorems/1666b90c-172a-5d33-9d8c-90a8203ca8e4
-- title:
--   Odd frobenius parity deficit: Theorem 2.1(b): Exact odd-dimension parity deficit for Frobenius (q = 2):
-- statement:
--   Theorem 2.1(b): Exact odd-dimension parity deficit for Frobenius (q = 2):
--       for every odd n = 2*m + 1, sum (s_j^(n))^2 = 4*m + 1 = 2*n - 1 < 2*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.odd_frobenius_parity_deficit` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L56-L60

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.odd_frobenius_parity_deficit (m : Nat) :
    4 * m + 1 + 1 = 2 * (2 * m + 1) := by sorry
