-- Prove2me | Theorems.hex_24.hex_83.Thm_FourBlockIP_Lemma6_residue_guessing
-- name    : FourBlockIP.Lemma6.residue_guessing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:56.266784+00:00
-- url     : https://prove2.me/theorems/24835416-fd82-59f8-95ec-f660ab4cd4f8
-- title:
--   Lemma 18 of [Lig26] / Lemma 6 of KLL: guessing the residue of $y$ modulo $M$
-- statement:
--   Let $M\ge1$ and let $F:\mathbb Z^p\to\mathbb R\cup\{\pm\infty\}$ be any objective. Then minimising over all $y\in\mathbb Z^p$ is the same as first fixing a residue vector $\hat r\in\{0,1,\dots,M-1\}^p$ and minimising over the fixed-phase lattice $\hat r+M\mathbb Z^p$:
--
--   $$\inf_{y\in\mathbb Z^p}F(y)=\min_{\hat r\in\{0,\dots,M-1\}^p}\ \inf_{v\in\mathbb Z^p}F(\hat r+Mv).$$
--
--   This is the residue-guessing step in the proof of Lemma 18 of [Lig26], which is Lemma 6 of Koutecký–Lassota–Ligthart. Each of the $M^p$ fixed-phase problems has a convex extensible objective in $v$ and can be solved by a fixed-dimension convex IP algorithm. The best of the $M^p$ answers then solves the original problem, which accounts for the factor $M^p$ in the running time.
--
--   **Formalization Note** Infima are taken in `EReal`; the residue vector ranges over `Fin p → Fin M`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 21, proof of Lemma 18 (= Lemma 6 of Koutecký–Lassota–Ligthart, 4-Block IP is in FPT): 'To solve (15), we guess the remainder of each of the coordinates of y modulo M, i.e., we guess the vector r̂ ∈ {0, 1, ..., M − 1}^p so that there is an optimal solution to (15) of the form y = r̂ + Mv for some v ∈ Z^p. ... In this way, we can obtain an optimal solution v to (16) for each guess of r̂, of which the best yields the value of y in an optimal solution to (15).'

import Mathlib

namespace FourBlockIP.Lemma6

theorem residue_guessing {p M : ℕ} (hM : 1 ≤ M) (F : (Fin p → ℤ) → EReal) :
    (⨅ y, F y) = ⨅ (r : Fin p → Fin M), ⨅ (v : Fin p → ℤ), F (fun i => ((r i : ℕ) : ℤ) + (M : ℤ) * v i) := by sorry

end FourBlockIP.Lemma6
