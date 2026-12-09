-- Prove2me | Theorems.hex_0e.hex_cc.Thm_BesselWronskianParity_wronskian_pair_antisym
-- name    : BesselWronskianParity.wronskian_pair_antisym
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:54:44.329546+00:00
-- url     : https://prove2.me/theorems/0ecc310d-fb40-56c2-aede-e7d446878658
-- title:
--   Wronskian pair antisym: Exact pair-level algebraic core of the sine-series Wronskian identity
-- statement:
--   Exact pair-level algebraic core of the sine-series Wronskian identity.
--       Given s_m = sin(m t), c_m = cos(m t), s_n = sin(n t), c_n = cos(n t),
--       sin((m+n)t) = s_m c_n + c_m s_n and sin((n-m)t) = c_m s_n - s_m c_n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselWronskianParity.wronskian_pair_antisym` from `lean/BesselWronskianParity.lean` (`ARR-2026-3FHSR0Q6W49X38F6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean#L25-L34

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem BesselWronskianParity.wronskian_pair_antisym
    (m n a_m a_n b_m b_n s_m c_m s_n c_n : Int) :
    2 * ((m * a_m * c_m) * (b_n * s_n) - (a_m * s_m) * (n * b_n * c_n)
       + (n * a_n * c_n) * (b_m * s_m) - (a_n * s_n) * (m * b_m * c_m))
    = (a_m * b_n - a_n * b_m)
      * ((m - n) * (s_m * c_n + c_m * s_n) + (m + n) * (c_m * s_n - s_m * c_n)) := by sorry
