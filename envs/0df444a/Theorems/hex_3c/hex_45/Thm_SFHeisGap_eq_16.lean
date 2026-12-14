-- Prove2me | Theorems.hex_3c.hex_45.Thm_SFHeisGap_eq_16
-- name    : SFHeisGap.eq_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:40.89261+00:00
-- url     : https://prove2.me/theorems/3c4511fa-00ec-5116-ad21-83d7875ffb06
-- title:
--   Eq. (16) — Schwarz-lemma bound $\Delta_s\le(s/t)\Delta_t$ for the image diameters of closed polydisks
-- statement:
--   Let $g$ be holomorphic on the open polydisk $\mathbb D^n_r=\{z\in\mathbb C^n:\|z\|_\infty<r\}$ and $0<s<t<r$. With $\Delta_s=\operatorname{diam}g(\overline{\mathbb D^n_s})$ and $\Delta_t=\operatorname{diam}g(\overline{\mathbb D^n_t})$, the diameters of the images of the closed polydisks $\{\|z\|_\infty\le s\}$ and $\{\|z\|_\infty\le t\}$, one has $\Delta_s\le\frac st\Delta_t$ (16).
--
--   Differences from the source:
--   - generalization: the ratio function g = f_ϕ/f_ψ of the proof of Theorem 2 and 1/r < s < t < r → any g : ℂ^n → ℂ holomorphic (DifferentiableOn ℂ) on the open sup-norm ball of radius r, and any 0 < s < t < r; reason: the paper's g is holomorphic on 𝔻^n_r and 1/r < s implies 0 < s, so the statement specializes to (16); the paper's proof (Schwarz lemma on F(ζ)) uses only holomorphy of g
--   - encoding: diam(M) = max |z − z'| for compact M → Metric.diam of the image of Metric.closedBall 0 s in the sup norm; reason: g is continuous on the compact closed polydisk inside 𝔻^n_r, so the image is compact and Metric.diam is the paper's maximum
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Eq. (16) (proof of Theorem 2), p. 8

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Eq. (16)** (arXiv:2607.14401v1, proof of Theorem 2, p. 8). Let `g` be holomorphic on the open
polydisk `𝔻^n_r = {z ∈ ℂ^n : ‖z‖_∞ < r}` and `0 < s < t < r`. Then
`Δ_s ≤ (s/t) Δ_t`, where `Δ_s = diam g(closed 𝔻^n_s)` and `Δ_t = diam g(closed 𝔻^n_t)` are the
diameters of the images of the closed polydisks `{‖z‖_∞ ≤ s}`, `{‖z‖_∞ ≤ t}`. (The paper applies it
to the ratio function `g` with `1/r < s < t < r`.) -/
theorem eq_16 {n : ℕ} (r : ℝ) (g : (Fin n → ℂ) → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (htr : t < r) :
    Metric.diam (g '' Metric.closedBall 0 s) ≤ s / t * Metric.diam (g '' Metric.closedBall 0 t) := by sorry

end SFHeisGap
