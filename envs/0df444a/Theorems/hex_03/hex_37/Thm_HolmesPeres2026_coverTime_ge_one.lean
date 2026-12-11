-- Prove2me | Theorems.hex_03.hex_37.Thm_HolmesPeres2026_coverTime_ge_one
-- name    : HolmesPeres2026.coverTime_ge_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:33:13.119106+00:00
-- url     : https://prove2.me/theorems/0337173a-4362-50a8-86a9-9ca392c3ba51
-- title:
--   $f_x(\mathbf 1)\ge1$: the cover time from $x$ is at least $1$
-- statement:
--   Let $P$ be an irreducible transition matrix on a finite set $V$ with $|V|\ge2$. For every $x$, the expected cover time $f_x(\mathbf 1)=E_x[\tau_{\mathbf 1}]$ is at least $1$.
-- source:
--   M. Holmes, Y. Peres, Monotonicity of multiple-cover times under uniform speed-up, arXiv:2612.04666v1 (2026), proof of Theorem 1.1 ($g_x(1)=f_x(1)\ge1$)

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

namespace HolmesPeres2026

theorem coverTime_ge_one {V : Type*} [Fintype V] [DecidableEq V] (P : V → V → ℝ) (hP : IsStochastic P) (hirr : IsIrreducible P)
    (hV : 2 ≤ Fintype.card V) (x : V) :
    1 ≤ expCover P x (fun _ => 1) := by sorry

end HolmesPeres2026
