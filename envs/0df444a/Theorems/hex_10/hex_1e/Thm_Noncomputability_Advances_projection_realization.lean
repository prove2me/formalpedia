-- Prove2me | Theorems.hex_10.hex_1e.Thm_Noncomputability_Advances_projection_realization
-- name    : Noncomputability.Advances.projection_realization
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:17:13.512768+00:00
-- url     : https://prove2.me/theorems/101e7063-8954-5645-a7cb-49e1c778791e
-- title:
--   Every nonzero bipartite projection realizes a channel entropy threshold
-- statement:
--   Let $\Pi$ be a nonzero orthogonal projection on $E\otimes B$ in finite dimensions. There is a channel $N$ with output $E$, environment $B$, and an isometry $V$ from an input space of dimension $\operatorname{rank}\Pi$ such that
--
--   $$
--   V^*V=I,\qquad VV^*=\Pi.
--   $$
--
--   For $R\ge0$ let $\omega_n(R)$ be the greatest squared projection norm onto the range of $\Pi^{\otimes n}$ among unit vectors with Schmidt rank at most $2^{\lfloor nR\rfloor}$. The supremum $\Lambda_N(R)$ of the $n$th roots of the corresponding maximal leading output eigenvalue masses is the least nonnegative $b$ such that $\omega_n(R)\le b^n$ at every positive length. Writing $h_\infty(N)$ for regularized minimum output entropy in bits,
--
--   $$
--   \begin{aligned}
--   R<h_\infty(N)
--   &\iff\exists b\in\mathbb Q\cap(0,1)\ \forall n\ge1,\ \omega_n(R)\le b^n,\\
--   h_\infty(N)\le R &\iff \Lambda_N(R)=1.
--   \end{aligned}
--   $$
--
--   One realization works simultaneously for all rates.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, lines 1926–1954 and Proposition 6, equation (23), lines 1971–1978.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances
open Nonadditivity.Channels
open scoped Matrix

theorem Noncomputability.Advances.projection_realization {d e : ℕ} (P : Bipartite d e)
    (hP : P.IsHermitian) (hi : P * P = P) (hne : P ≠ 0) :
    ∃ (ha : 0 < P.rank) (hd : 0 < d)
      (N : KrausChannel (Fin P.rank) (Fin d) (Fin e)),
      let T : Channel := ⟨P.rank, d, e, ha, hd, N⟩
      let V : Matrix (Fin d × Fin e) (Fin P.rank) ℂ := Matrix.of fun p i => N.kraus p.2 p.1 i
      Vᴴ * V = 1 ∧ V * Vᴴ = P ∧
        ∀ R : ℝ, 0 ≤ R →
          IsLeast {b : ℝ | UniformBound P R b} (Lambda T R) ∧
          projectionBase P R = Lambda T R ∧
          (R < T.hInf ↔ ∃ b : ℚ, 0 < b ∧ b < 1 ∧ UniformBound P R b) ∧
          (T.hInf ≤ R ↔ projectionBase P R = 1) := by sorry
