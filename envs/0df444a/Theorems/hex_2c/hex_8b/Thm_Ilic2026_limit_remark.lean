-- Prove2me | Theorems.hex_2c.hex_8b.Thm_Ilic2026_limit_remark
-- name    : Ilic2026.limit_remark
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:03:22.831777+00:00
-- url     : https://prove2.me/theorems/2c8b45ff-5e9b-502c-863f-834ddd7b963c
-- title:
--   Remark 3.4(b): $R(G)/|V(G)|\to\frac{c^2+c+1}{2(c+1)(2c+1)}$
-- statement:
--   For $c>0$, with $s=k$ and $|B_i|=\lceil ck\rceil$, $R(G_{k,k,\lceil ck\rceil})/|V(G_{k,k,\lceil ck\rceil})|\to\frac{c^2+c+1}{2(c+1)(2c+1)}$ as $k\to\infty$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Remark 3.4(b)

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem limit_remark (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ => randic (Gskm k k ⌈c * k⌉₊) / Nat.card (GV k k ⌈c * k⌉₊))
      Filter.atTop (nhds ((c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1)))) := by sorry

end Ilic2026
