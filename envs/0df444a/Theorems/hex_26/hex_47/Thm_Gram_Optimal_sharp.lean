-- Prove2me | Theorems.hex_26.hex_47.Thm_Gram_Optimal_sharp
-- name    : Gram.Optimal.sharp
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:49:44.223325+00:00
-- url     : https://prove2.me/theorems/264734d4-2fb4-5e89-8e41-a81561c62b06
-- title:
--   Theorem 1. Optimal radial coefficient
-- statement:
--   Fix $k\ge2$ and an optimizer with diagonal second moment $l$, energy $L$, and radius function $r(y)=\sum_i b_i y_i^2$. For a real $C$, the inequality
--   $$
--   C\,\mathbb E[(r(Y)-1)^2]\le E_k(Y)-L
--   $$
--   holds for every finite competitor with the same second moment if and only if $C\le2L(k-1)$. Thus the variance coefficient cannot increase even if the tensor term is dropped.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Theorem 1 and Section 5, radial coefficient, p. 4

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
open Gram
open Finset Filter Topology
variable {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ}

theorem Gram.Optimal.sharp (hk : 2 ≤ k) (h : Optimal k l b L p X) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Fits l q Y →
      C * (∑ t, q t * (rad b (Y t)-1)^2) ≤ energy (2*k) q Y - L) ↔
    C ≤ 2 * L * ((k:ℝ)-1) := by sorry
