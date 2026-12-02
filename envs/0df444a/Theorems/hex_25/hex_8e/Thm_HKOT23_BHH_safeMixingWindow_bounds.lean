-- Prove2me | Theorems.hex_25.hex_8e.Thm_HKOT23_BHH_safeMixingWindow_bounds
-- name    : HKOT23.BHH.safeMixingWindow_bounds
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:24:31.47434+00:00
-- url     : https://prove2.me/theorems/258e560a-b5b3-5cee-81b5-b5546cc9db7b
-- title:
--   Size and exponential growth of the safe mixing window
-- statement:
--   For each positive integer $r$, put $\ell(r)=6\,\operatorname{clog}_2(2r)$, where $\operatorname{clog}_2$ is the natural ceiling logarithm. Then
--   $$0<\ell(r)\le6r,\qquad 64r^3\le2^{\ell(r)}.$$
--
--   These elementary bounds give enough slack for the direct overlap estimate at the repaired BHH mixing window.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHWindowBudget.lean`, lines 19–32 (module `Solutions.HKOT23BHHWindowBudget`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.safeMixingWindow_bounds {r : ℕ} (hr : 0 < r) :
    0 < HKOT23.BHH.safeMixingWindow r ∧ HKOT23.BHH.safeMixingWindow r ≤ 6*r ∧
      64*r^3 ≤ 2^HKOT23.BHH.safeMixingWindow r := by sorry
