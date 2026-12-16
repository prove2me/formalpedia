-- Prove2me | Theorems.hex_2d.hex_fb.Thm_Chemotaxis_Paper1_exists_initial_chiPosWholeLineSupercriticalRectangle
-- name    : Chemotaxis.Paper1.exists_initial_chiPosWholeLineSupercriticalRectangle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:09.557102+00:00
-- url     : https://prove2.me/theorems/2dfb5d2a-31c2-50da-90b7-dbb9643ae84d
-- title:
--   Conditional existence of an eventual whole-line rectangle at supercritical scaling
-- statement:
--   Consider the global Cauchy density $u(t,x)$ on $\mathbb R$, with time $t$ and spatial coordinate $x$. Let the real exponents $m,\alpha,\gamma\ge1$ govern chemotactic mobility, logistic damping, and signal production, respectively. Assume that the chemotactic sensitivity $\chi$ satisfies $0<\chi<1/2$ and $m+\gamma-1<\alpha$. The strict exponent inequality places the parameters in the supercritical positive-sensitivity branch of the Cauchy ceiling regime. The result is conditional on a bounded, uniformly continuous, nonnegative initial density $u_0$ that is uniformly positive, meaning that some $a>0$ satisfies $u_0(x)\ge a$ for every $x\in\mathbb R$.
--
--   There exist a real start time $t_0$ and real density bounds $\ell$ and $M$ with the following properties.
--
--   1. The bounds satisfy $0<\ell<1<M$ and enclose the density uniformly in space after the start time
--   $$
--   \ell\le u(t,x)\le M\qquad\text{for every }t\ge t_0\text{ and every }x\in\mathbb R.
--   $$
--   2. The floor residual $1-\ell^\alpha-\chi\ell^{m-1}(M^\gamma-\ell^\gamma)$ and the ceiling residual $M^\alpha-1-\chi M^{m-1}(M^\gamma-\ell^\gamma)$ are both strictly positive.
--   3. The upper bound also satisfies $M^\alpha<2$.
--
--   The result supplies a starting rectangle for supercritical barrier updates. In addition to the two strict residuals, it supplies the ceiling restriction that preserves the scalar reserve for the lower bound.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosSupercriticalRectangle.lean, lines 981-1214, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_84.hex_db.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalRectangle
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem Chemotaxis.Paper1.exists_initial_chiPosWholeLineSupercriticalRectangle
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hsuper : p.m + p.γ - 1 < p.α)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    Nonempty (ChiPosWholeLineSupercriticalRectangle p
      (wholeLineCauchyGlobalU p u₀)) := by sorry
