-- Prove2me | Theorems.hex_07.hex_e6.Thm_IDPDilation_proposition_23_line_interpolation
-- name    : IDPDilation.proposition_23_line_interpolation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:54:49.370759+00:00
-- url     : https://prove2.me/theorems/07e6b713-3a8b-4f02-a86d-b1cefded9908
-- title:
--   Proposition 23 of [Lig26]: convex extensibility along a line gives $h(v)\le\frac{i-1}{i}h(0)+\frac1i h(iv)$
-- statement:
--   Let $h:\mathbb Z^m\to\mathbb R\cup\{\pm\infty\}$ be convex extensible on a set $S\subseteq\mathbb Z^m$: there is a function $F:\mathbb R^m\to\mathbb R\cup\{\pm\infty\}$ with convex epigraph that agrees with $h$ on $S$. Let $v\in\mathbb Z^m$ and $i\ge1$ be such that $0$, $v$ and $iv$ all lie in $S$, and suppose $h(0)=a$ and $h(iv)=b$ are finite. Then
--
--   $$h(v)\le\frac{i-1}{i}\,h(0)+\frac1i\,h(iv).$$
--
--   In the proof of Proposition 23 of [Lig26], $S$ is the set of lattice points on the line through $0$ and $M[i;i^2]$, and $v=M[1;i]$. With $h(0)=0$ and $h(M[i;i^2])=Mc_i$ this gives $h(M[1;i])\le\frac Mic_i$, which forces any optimal solution for $M[1;i]$ to avoid the expensive columns.
--
--   **Formalization Note** Convex extensibility is `FourBlockIP.FPT.ConvexExtensibleOnExt` (extended-real values, convex epigraph). Integer vectors are embedded via `castVec`, and $iv$ is the integer scalar multiple `(i : ℤ) • v`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, proof of Proposition 23: 'Now, convex extensibility along the line from 0 to M[i; i^2] on MZ^2 shows that h([M; Mi]) ≤ ((i−1)/i) h(0) + (1/i) h(i·[M; Mi]) = (M/i) c_i.'

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

namespace IDPDilation

theorem proposition_23_line_interpolation {m : ℕ} (h : (Fin m → ℤ) → EReal) (S : Set (Fin m → ℤ))
    (hS : ConvexExtensibleOnExt h S) (v : Fin m → ℤ) (i : ℕ) (hi : 1 ≤ i)
    (h0 : (0 : Fin m → ℤ) ∈ S) (hv : v ∈ S) (hiv : (i : ℤ) • v ∈ S) (a b : ℝ)
    (ha : h 0 = a) (hb : h ((i : ℤ) • v) = b) :
    h v ≤ ((((i : ℝ) - 1) / i * a + 1 / i * b : ℝ) : EReal) := by sorry

end IDPDilation
