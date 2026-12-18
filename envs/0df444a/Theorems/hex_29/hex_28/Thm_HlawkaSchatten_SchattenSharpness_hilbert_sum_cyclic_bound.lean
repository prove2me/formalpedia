-- Prove2me | Theorems.hex_29.hex_28.Thm_HlawkaSchatten_SchattenSharpness_hilbert_sum_cyclic_bound
-- name    : HlawkaSchatten.SchattenSharpness.hilbert_sum_cyclic_bound
-- status  : Proved
-- author  : @DavidDenisov
-- created : 2026-12-17T23:19:51.928707+00:00
-- url     : https://prove2.me/theorems/29288af1-057a-5fc5-9c05-a732bb067bc1
-- title:
--   The cyclic Hlawka bound for finite sums of Hilbert spaces for all real p ≥ 2
-- statement:
--   For $2\le p<\infty$, let $H$ be any finite-dimensional real inner-product space. On the space of sequences of $n$ vectors from $H$ use the norm
--   $$
--    M(x)=\left(\sum_{i=1}^n\|x_i\|_2^p\right)^{1/p}.
--   $$
--   Write $S=M(x)+M(y)+M(z)$. For every such triple,
--   $$
--    S-M(x+y+z)\le K_p\big(2S-M(x+y)-M(x+z)-M(y+z)\big),
--   $$
--   where $K_p$ is the cyclic constant from the diagonal problem. This allows the coordinates within a column to be arbitrary real Hilbert vectors. It applies to the column-length norm of three operators in any fixed basis.
-- source:
--   Matrix Hlawka mission https://prove2.me/missions/49b70bc2-47db-4a02-9c0e-09cb693faab8 • Real symmetric reduction https://prove2.me/theorems/f23e26b6-a96a-4703-a78f-9238713ef33a. New formulation by Codex, drawing on Ezzeri Esa’s Schatten and cyclic definitions and the Prove2Me diagonal campaign.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.SchattenSharpness.hilbert_sum_cyclic_bound (p : ℝ) (hp : 2 ≤ p) (n : ℕ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    HasHlawkaConstant (lpNorm p : (Fin n → H) → ℝ) (cyclicConstant p) := by sorry
