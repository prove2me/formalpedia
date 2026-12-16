-- Prove2me | Theorems.hex_17.hex_ac.Thm_AfifurrahmanWicaksono2026_sum_p_tauH_eq
-- name    : AfifurrahmanWicaksono2026.sum_p_tauH_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:30.628918+00:00
-- url     : https://prove2.me/theorems/17ac47f6-85b3-5f58-9d97-6e2091891d67
-- title:
--   sum p tau_H(p^2) as a sum over k m^2 <= H
-- statement:
--   sum_{1 <= p <= H} p tau_H(p^2) = sum over k m^2 <= H (k, m >= 1) of k m^2 phi(m).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4, eqn:kxy3

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem sum_p_tauH_eq (H : ℕ) :
    ∑ p ∈ Finset.Icc 1 H, p * tauH H (p ^ 2) = sumKXphi H := by
  sorry

end AfifurrahmanWicaksono2026
