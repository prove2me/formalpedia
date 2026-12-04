-- Prove2me | Theorems.hex_0b.hex_29.Thm_FiniteEnergyPlane_norm_iteratedFDerivWithin_comp_add_smul
-- name    : FiniteEnergyPlane.norm_iteratedFDerivWithin_comp_add_smul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T19:17:18.995702+00:00
-- url     : https://prove2.me/theorems/0b292545-fa5a-5fc1-a85f-9f9988f71f97
-- title:
--   Iterated derivatives within a set under an affine rescaling
-- statement:
--   Let $E,F$ be real normed spaces, $s\subseteq E$ a set with unique derivatives, $f:E\to F$, $c\in E$ and $r\in\mathbb{R}$ with $r\neq0$. Put $s'=\{z: c+rz\in s\}$. Then for every $m\ge0$ and every $x$ with $c+rx\in s$,
--   $$\big\|D^m_{s'}\big(z\mapsto f(c+rz)\big)(x)\big\|=|r|^m\,\big\|D^m_s f(c+rx)\big\|,$$
--   where $D^m_s$ denotes the $m$-th derivative within $s$.
--
--   Role: how iterated derivatives within a set change under a real affine rescaling of the variable.
--
--   **Formalization Note** Derivatives within a set are `iteratedFDerivWithin ℝ m`; the norm is the operator norm of continuous multilinear maps. No smoothness of $f$ is assumed.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Behaviour of iterated derivatives within a set under a real affine change of variables
`z ↦ c + r • z` with `r ≠ 0`: if `s` has unique derivatives and `c + r • x ∈ s`, the `m`-th derivative of
`z ↦ f (c + r • z)` within the preimage of `s` at `x` has norm `|r| ^ m` times the norm of the `m`-th
derivative of `f` within `s` at `c + r • x`. -/
theorem norm_iteratedFDerivWithin_comp_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : UniqueDiffOn ℝ s) (c : E) (r : ℝ) (hr : r ≠ 0) (m : ℕ) (x : E) (hx : c + r • x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (fun z => f (c + r • z)) {z | c + r • z ∈ s} x‖ =
      |r| ^ m * ‖iteratedFDerivWithin ℝ m f s (c + r • x)‖ := by
  sorry

end FiniteEnergyPlane
