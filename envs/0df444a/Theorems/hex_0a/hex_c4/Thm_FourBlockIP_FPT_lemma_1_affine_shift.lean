-- Prove2me | Theorems.hex_0a.hex_c4.Thm_FourBlockIP_FPT_lemma_1_affine_shift
-- name    : FourBlockIP.FPT.lemma_1_affine_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:45.585289+00:00
-- url     : https://prove2.me/theorems/0ac4a6dc-d3c0-5bcf-a737-6e715a309ade
-- title:
--   Lemma 1 of KLL: subtracting an affine function preserves integer midpoint convexity
-- statement:
--   Let $f:\mathbb Z^m\to\mathbb R$ be integer midpoint convex, i.e.
--
--   $$f(x)\le\tfrac12f(x-p)+\tfrac12f(x+p)\qquad\text{for all }x,p\in\mathbb Z^m,$$
--
--   and let $h(x)=a^\top x+c$ be an affine function with $a\in\mathbb R^m$, $c\in\mathbb R$. Then $g=f-h$ is again integer midpoint convex.
--
--   In the proof of Lemma 1 of Koutecký–Lassota–Ligthart, $h$ interpolates $f$ at the dilated simplex vertices $k z_i$. The midpoint convexity of $g=f-h$ is what lets the maximiser argument on $kP$ run.
--
--   **Formalization Note** Integer midpoint convexity is `FourBlockIP.FPT.IntMidpointConvex`; the affine function is $x\mapsto\sum_ja_jx_j+c$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, pp. 5-6, proof of Lemma 1: '... there exists an affine function h: R^n → R so that h(k·z_i) = f(k·z_i) and h(k·z) = Σ λ_i f(k·z_i). Consider g: Z^n → R defined by g(x) = f(x) − h(x), which is integer midpoint convex.'

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

namespace FourBlockIP.FPT

theorem lemma_1_affine_shift {m : ℕ} (f : (Fin m → ℤ) → ℝ) (hf : IntMidpointConvex f)
    (a : Fin m → ℝ) (c : ℝ) :
    IntMidpointConvex (fun x => f x - ((∑ j, a j * (x j : ℝ)) + c)) := by sorry

end FourBlockIP.FPT
