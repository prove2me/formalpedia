-- Prove2me | Theorems.hex_0c.hex_34.Thm_LowRandomnessDP_KNorm_Aux_mssp_of_points
-- name    : LowRandomnessDP.KNorm.Aux.mssp_of_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:58.721635+00:00
-- url     : https://prove2.me/theorems/0c34196a-d7c8-4e77-ac76-0165eb93c3d1
-- title:
--   A covering point set with bounded local counts yields a multi-scale secluded partition
-- statement:
--   Let $d\ge1$, let $K$ be an admissible body, and let $S\subseteq\mathbb R^d$ be countable such that every point lies within $\|\cdot\|_K$-distance $1$ of $S$. Let $k:\mathbb N\to\mathbb N$ satisfy, for every $\ell\in\{1,\dots,d\}$, $k(\ell)\ge1$ and: every closed $\|\cdot\|_K$-ball of radius $1+1/\ell$ contains at most $k(\ell)$ points of $S$. Then for every $\rho>0$ there is a partition $\mathcal P$ of $\mathbb R^d$ into countably many nonempty cells, with a representative in each cell, that is a $(k,\rho)$-multi-scale secluded partition (Definition 1.5): every point of a cell is within distance $\rho$ of the cell's representative, and for each $\ell\in\{1,\dots,d\}$ every closed ball of radius $\rho/\ell$ meets at most $k(\ell)$ cells.
--
--   This is the final step of the proof of Lemma 3.1: assign every point to a nearby point of $\rho S$ (the points of $\rho S$ to themselves); the cells are the fibres of this assignment and the representatives are the points of $\rho S$.
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §3.1 end of proof of Lemma 3.1 (PDF p. 10): the cells assigned to the points of a covering set S yield an MSSP, rescaled to any ρ

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem mssp_of_points {d : ℕ} (hd : 0 < d) (K : Set (Vec d))
    (hK : IsBody K) (S : Set (Vec d)) (hS : S.Countable)
    (hcover : ∀ v, ∃ s ∈ S, kNorm K (v - s) ≤ 1) (k : ℕ → ℕ)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → 0 < k ℓ ∧
      ∀ v, CountLe {s ∈ S | kNorm K (s - v) ≤ 1 + 1 / (ℓ : ℝ)} (k ℓ))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ P : CellPartition d, IsMSSP K P k ρ ∧ P.cells.Countable := by sorry

end LowRandomnessDP.KNorm.Aux
