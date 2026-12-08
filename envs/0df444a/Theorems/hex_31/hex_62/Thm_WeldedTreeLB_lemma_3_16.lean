-- Prove2me | Theorems.hex_31.hex_62.Thm_WeldedTreeLB_lemma_3_16
-- name    : WeldedTreeLB.lemma_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:23.962602+00:00
-- url     : https://prove2.me/theorems/31620ade-d747-50e5-a2ef-984b7992cd77
-- title:
--   Lemma 3.16 — clipping: ‖Π_{≤t}|^{x,c} − Π_{≤t}‖ ≤ 64t²N^{−1/4}
-- statement:
--   For every even $n\ge2$ ($N=2^n$), every query $(x,c)$ and every integer $t\ge0$: $\|\Pi_{\le t}|^{x,c}-\Pi_{\le t}\|\le\delta_t:=64t^2N^{-1/4}$.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - encoding: |A,B⟩ normalized by ∑ w = 1 (eq. (65)), undefined when M(A,B) = ∅ → |A,B⟩ := 0 when M(A,B) = ∅; reason: the spans H_{≤t} are unchanged
--   - reading: |(A,B)| = |C(A,B)|, the number of vertices of the core forest (Definition 3.14) → the sum over length-n/2 prefixes p, on both sides, of #{u ∈ cl(A_p) : |u| ≥ min(|g_p|, n)}; reason: the minimal connected subtree of cl(A_p) containing a_p and the marks is exactly the set of prefixes extending a_p
--   - reading: the extension of (A,B) by (x,c) and "M(A,B)|^{x,c}" (p. 18) → Admits: no word labeled x, or the missing blue root edge, or the extended word is already marked, or some fresh label s ∉ Im(P) and some database extending D lie in M of the extended description; reason: the extension rule of p. 18 made explicit; "one valid partner suffices" is the existential over extensions
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma 3.16, p. 18

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_0b.hex_55.Def_WeldedTreeLB_Params

namespace WeldedTreeLB

/-- **Lemma 3.16** (Clipping; arXiv:2609.26712v1, Lemma 3.16, p. 18, eq. (71)). For every even
`n ≥ 2` (`N = 2^n`), every query `(x, c)` and every integer `t ≥ 0`,
`‖Π_{≤t}|^{x,c} − Π_{≤t}‖ ≤ δ_t := 64 t² N^{-1/4}`. -/
theorem lemma_3_16 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (x : Lbl n) (c : Color) (t : ℕ) :
    ‖PiLeClip n t x c - PiLe n t‖ ≤ 64 * (t : ℝ) ^ 2 / quarterN n := by sorry

end WeldedTreeLB
