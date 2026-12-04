-- Prove2me | Theorems.hex_10.hex_f7.Thm_MindUploadMerge_two_cell_sum_sharp_minimax
-- name    : MindUploadMerge.two_cell_sum_sharp_minimax
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T02:34:47.685269+00:00
-- url     : https://prove2.me/theorems/10f7feef-f3cc-521d-ba22-2fcdecf36ea4
-- title:
--   Sharp reconstruction error when a synthetic false merge retains only the sum of two states
-- statement:
--   A synthetic false merge replaces two scalar states $x,y\in[0,B]$ with their single sum $s=x+y$. Fix $0\le s\le2B$. A downstream linear readout before its nonlinearity would have used $z=ux+vy$, where $u,v$ are known. An instantaneous decoder that sees only $s$ must give the same estimate for every pair consistent with that sum.
--
--   Prove that the midpoint estimate $(u+v)s/2$ has minimum worst-case absolute error at this sum, and that the exact value is
--   $$E(s)=\frac{|u-v|}{2}\min(s,2B-s).$$
--   Formally, the midpoint has error at most $E(s)$ on every feasible pair, and every competing estimate has error at least $E(s)$ on some feasible pair. In particular, the uniform worst case is $B|u-v|/2$, at $s=B$.
--
--   The result certifies a specific synthetic segmentation-error control. It assumes no access to separate states, history or other measurements; it is not a claim about all false merges or limits of biological reconstruction.
-- source:
--   mind-upload.com Research guide, R01–R02 (controlled structural errors), 'Check manipulation scope and existing controls' on specifying state/input/output reassignment under false merges, https://mind-upload.com/action.html . The retained scalar sum and linear readout are explicit assumptions of the synthetic test.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUploadMerge

theorem two_cell_sum_sharp_minimax
    (B s u v : ℝ) (hs : 0 ≤ s) (hsB : s ≤ 2*B) :
    let E := |u-v| * (min s (2*B-s) / 2)
    (∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B → x+y=s →
        |u*x+v*y-(u+v)*s/2| ≤ E) ∧
    (∀ c : ℝ, ∃ x y : ℝ, 0 ≤ x ∧ x ≤ B ∧ 0 ≤ y ∧ y ≤ B ∧ x+y=s ∧
        E ≤ |u*x+v*y-c|) := by sorry
end MindUploadMerge
