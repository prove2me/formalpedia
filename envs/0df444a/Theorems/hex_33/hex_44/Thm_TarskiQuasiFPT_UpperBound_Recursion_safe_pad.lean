-- Prove2me | Theorems.hex_33.hex_44.Thm_TarskiQuasiFPT_UpperBound_Recursion_safe_pad
-- name    : TarskiQuasiFPT.UpperBound.Recursion.safe_pad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:08:31.626162+00:00
-- url     : https://prove2.me/theorems/33448e17-065c-5f7e-b1e1-bfd3369eab06
-- title:
--   SafeTarski$^*$ solvers pass to lower dimensions by padding
-- statement:
--   Let $1\le d\le m$ and $B\in\mathbb N$. If some deterministic decision tree finds a solution of every safe labelled function $[n]^m\to[n]^m\times\{\pm1\}$ within $B$ queries, then some deterministic decision tree finds a solution of every safe labelled function $[n]^d\to[n]^d\times\{\pm1\}$ within $B$ queries. In other words $\mathrm{SafeTarski}^*(n,d)\le\mathrm{SafeTarski}^*(n,m)$ for $1\le d\le m$, the monotonicity in the dimension used in the proof of Theorem 5.
-- source:
--   Chen–Gao–Li–Rubinstein–Yannakakis, STOC 2027 submission #403, proof of Theorem 5 (p. 13: SafeTarski*(n,d) is nondecreasing in d)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound

/-- padding: a safe solver in dimension `m` gives one in every dimension `1 ≤ d ≤ m`. -/
theorem Recursion.safe_pad {n d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n m) (Point n m × Label) (Point n m),
      ∀ g : Point n m → Point n m × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ U : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ g : Point n d → Point n d × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B := by sorry

end TarskiQuasiFPT.UpperBound
