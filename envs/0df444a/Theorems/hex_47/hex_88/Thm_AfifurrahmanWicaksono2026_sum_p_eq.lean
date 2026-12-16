-- Prove2me | Theorems.hex_47.hex_88.Thm_AfifurrahmanWicaksono2026_sum_p_eq
-- name    : AfifurrahmanWicaksono2026.sum_p_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:18:07.470293+00:00
-- url     : https://prove2.me/theorems/478822ae-0c1a-5298-b7aa-2312fa9dc454
-- title:
--   The sum of p over qr = p^2
-- statement:
--   sum over (p, q, r) in [1, H]^3 with p^2 = qr of p equals sum_{1 <= p <= H} p tau_H(p^2).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4, eqn:Mqr2

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem sum_p_eq (H : ℕ) :
    ∑ x ∈ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter
        (fun x => x.1 ^ 2 = x.2.1 * x.2.2), x.1
      = ∑ p ∈ Finset.Icc 1 H, p * tauH H (p ^ 2) := by
  sorry

end AfifurrahmanWicaksono2026
