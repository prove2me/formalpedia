-- Prove2me | Theorems.hex_35.hex_b2.Thm_HKOT23_BHH_doubled_window_gap_coefficient
-- name    : HKOT23.BHH.doubled_window_gap_coefficient
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:38.91317+00:00
-- url     : https://prove2.me/theorems/35b28c57-172b-5f37-acc0-c8fb7aa767fe
-- title:
--   A lower bound for the doubled-window martingale coefficient
-- statement:
--   Let $\ell\ge1$ be an integer and let $\gamma\ge0$ be real. Then
--   $$\frac\gamma{32\ell}\le\frac\gamma{2\ell}\left(1-\frac{\sqrt{2\ell}}{2\sqrt\ell}\right)^2.$$
--
--   This bounds the scalar coefficient in the conditional finite-chain energy criterion when $\varepsilon=1/(2\sqrt\ell)$. It does not establish a local gap, the needed mixing estimates, or an unconditional source Hamiltonian gap.
-- source:
--   Local proved source: [Solutions/HKOT23AmbientGapCoefficient.lean, theorem at line 25](/home/krivi/internship/lean/Solutions/HKOT23AmbientGapCoefficient.lean:25) (source module Solutions.HKOT23AmbientGapCoefficient). Local scalar coefficient estimates for the doubled boundary window and repaired epsilon=1/(2 sqrt ell); these inequalities do not assert an unconditional Hamiltonian gap. References: BHH16, https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
import Theorems.hex_c2.hex_1a.Thm_HKOT23_BHH_doubled_window_mixing_margin
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.doubled_window_gap_coefficient (ell : ℕ) (hell : 0 < ell)
    (gamma : ℝ) (hgamma : 0 ≤ gamma) :
    gamma/(32*(ell:ℝ)) ≤ gamma/(2*ell:ℕ)*
      (1-(1/(2*Real.sqrt (ell:ℝ)))*Real.sqrt (2*ell:ℕ))^2 := by sorry
