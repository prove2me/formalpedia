-- Prove2me | Theorems.hex_44.hex_dd.Thm_HeisenbergDavenport_t_eta_central_nonzero
-- name    : HeisenbergDavenport.t_eta_central_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:21.613545+00:00
-- url     : https://prove2.me/theorems/44dd2167-1ced-5942-acc1-e8375e38841b
-- title:
--   T eta central nonzero: Arithmetic exclusion core for `T_eta` and `T_s` (Theorem 3) valid for ALL odd moduli `p ≥ 3`
-- statement:
--   Arithmetic exclusion core for `T_eta` and `T_s` (Theorem 3) valid for ALL odd moduli `p ≥ 3`.
--       Any nonempty subsequence `U` of `T_eta` of length `≤ p` with zero abelian sum lies
--       on a single direction line (`areaSum = 0` in every ordering) and has nonzero central
--       coordinate `a2 + b2 + c2 + d (mod p)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergDavenport.t_eta_central_nonzero` from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L500-L541

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.t_eta_central_nonzero (p a1 a2 b1 b2 c1 c2 d : Nat)
    (hp : 3 ≤ p)
    (ha1 : a1 ≤ p - 1) (ha2 : a2 ≤ p - 1)
    (hb1 : b1 ≤ p - 1) (hb2 : b2 ≤ p - 1)
    (hc1 : c1 ≤ p - 1) (hc2 : c2 ≤ p - 1)
    (hd : d ≤ p - 1)
    (hlen_pos : 1 ≤ a1 + a2 + b1 + b2 + c1 + c2 + d)
    (hlen_le : a1 + a2 + b1 + b2 + c1 + c2 + d ≤ p)
    (hx0 : (a1 + a2 + c1 + c2) % p = 0)
    (hy0 : (b1 + b2 + c1 + c2) % p = 0) :
    (a2 + b2 + c2 + d) % p ≠ 0 := by sorry
