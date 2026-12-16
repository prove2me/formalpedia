-- Prove2me | Theorems.hex_3b.hex_15.Thm_Chemotaxis_Paper1_exists_initial_chiPosWholeLineRectangle
-- name    : Chemotaxis.Paper1.exists_initial_chiPosWholeLineRectangle
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:29:09.357557+00:00
-- url     : https://prove2.me/theorems/3b15a425-502b-552f-980d-d69085de4ac4
-- title:
--   Conditional existence of an eventual whole-line rectangle at critical scaling
-- statement:
--   Consider the global Cauchy density $u(t,x)$ on $\mathbb R$, with time $t$ and spatial coordinate $x$. Let the real exponents $m,\alpha,\gamma\ge1$ govern chemotactic mobility, logistic damping, and signal production, respectively. Assume that the chemotactic sensitivity $\chi$ satisfies $0<\chi<1/2$ and $\alpha=m+\gamma-1$. These restrictions place the parameters in the critical positive-sensitivity branch of the Cauchy ceiling regime, which requires $\chi<1$ at equality. The result is conditional on a bounded, uniformly continuous, nonnegative initial density $u_0$ that is uniformly positive, meaning that some $a>0$ satisfies $u_0(x)\ge a$ for every $x\in\mathbb R$.
--
--   There exist a real start time $t_0$ and real density bounds $\ell$ and $M$ with the following properties.
--
--   1. The bounds satisfy $0<\ell<1<M$ and enclose the density uniformly in space after the start time
--   $$
--   \ell\le u(t,x)\le M\qquad\text{for every }t\ge t_0\text{ and every }x\in\mathbb R.
--   $$
--   2. The floor residual $1-\ell^\alpha-\chi\ell^{m-1}(M^\gamma-\ell^\gamma)$ and the ceiling residual $M^\alpha-1-\chi M^{m-1}(M^\gamma-\ell^\gamma)$ are both strictly positive.
--
--   The result provides a starting pair of eventual whole-line bounds with the strict scalar margins needed for a subsequent coupled barrier update.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosRectangleSqueeze.lean, lines 495-711, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d4.hex_92.Def_Chemotaxis_Paper1_WholeLineCauchyGlobalGluing
import Definitions.hex_ad.hex_79.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem Chemotaxis.Paper1.exists_initial_chiPosWholeLineRectangle
    (p : CMParams) (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hpositive : UniformlyPositive u₀.1) :
    Nonempty (ChiPosWholeLineRectangle p
      (wholeLineCauchyGlobalU p u₀)) := by sorry
