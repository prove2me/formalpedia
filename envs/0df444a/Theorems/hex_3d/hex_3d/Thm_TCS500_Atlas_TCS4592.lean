-- Prove2me | Theorems.hex_3d.hex_3d.Thm_TCS500_Atlas_TCS4592
-- name    : TCS500.Atlas.TCS4592
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:38.964407+00:00
-- url     : https://prove2.me/theorems/3d3dd6e0-c5c3-5f56-8ab7-cd1f54baefe4
-- title:
--   Quasipolynomial accuracy exponent for Gaussian agnostic halfspace learning (TCS-4592)
-- statement:
--   Do there exist constants $C,K>0$ and one uniform randomized learner in the real-arithmetic model below such that, for every dimension $n\ge2$, rational inverse excess error $t\ge3$, and permitted Boolean target, its training cost plus output-evaluation cost is at most
--
--   $$
--   K n^{C\log_2 t}
--   $$
--
--    on every execution, and it succeeds with probability at least $2/3$? The target labels are deterministic: for every measurable $f:\mathbb R^n\to\{-1,+1\}$, a learner sees independent $(x,f(x))$ with $x\sim\gamma_n=N(0,I_n)$, and must output a predictor $h$ such that
--
--   $$
--   \Pr\left[\operatorname{err}_f(h)\le\operatorname{OPT}_n(f)+\frac1t\right]\ge\frac23,\qquad \operatorname{err}_f(h)=\Pr_{x\sim\gamma_n}[h(x)\ne f(x)],
--   $$
--
--    where
--
--   $$
--   \operatorname{OPT}_n(f)=\inf_{w\in\mathbb R^n,\ b\in\mathbb R}\Pr_{x\sim\gamma_n}[\operatorname{sgn}(\langle w,x\rangle+b)\ne f(x)].
--   $$
--
--   $\gamma_n$ is the Borel probability measure on $\mathbb R^n$ with density $(2\pi)^{-n/2}\exp(-\|x\|_2^2/2)$ with respect to Lebesgue measure; its coordinates are independent standard normal random variables. A halfspace predictor has the form $x\mapsto\operatorname{sgn}(\sum_i w_i x_i+b)$, with real coefficients and threshold and $\operatorname{sgn}(z)=+1$ for $z\ge0$, otherwise $-1$. Constant predictors are allowed by $w=0$. Affine halfspaces follow the source’s introductory definition, which includes a constant term; its later notation sometimes suppresses that term. No margin, bounded coefficient encoding, sparsity or homogeneity assumption is added. The infimum in $\operatorname{OPT}_n(f)$ does not presume an available optimum or supply its value to the learner.
--
--   The unknown target $f$ is any Borel-measurable Boolean function, fixed before the examples and learner coins are drawn. It need not itself be a halfspace. Each oracle request returns an independent Gaussian vector with its exact value under the same $f$; the learner cannot choose the sampled point, inspect code for $f$, ask for a label at a selected point, or query the optimum. There is no independent stochastic label distribution conditional on $x$ in this literal target-function formulation. The outer success probability includes all sample draws and internal randomness; error is measured on a fresh Gaussian input. The learner may output an improper predictor. The source uses $L^1$ notation: for $\{-1,+1\}$-valued $h,f$, $\mathbb E|h-f|=2\operatorname{err}_f(h)$. Thus excess disagreement $1/t$ is excess $L^1$ loss $2/t$, not $1/t$. This exact factor is kept separate from asymptotic runtime notation.
--
--   Computational convention: use one finite uniform real-arithmetic register program, with rational constants in its fixed code, integer control and rational public parameters $n,t$. It can copy real registers, apply $+,-,\times,\div$ to a constant number of registers, compare their values, branch and generate a fair random bit, each at unit arithmetic cost. Division by zero must be handled by a comparison before division. Discrete control, register access and writing an output instruction each cost one step. Sampling and loading an $n$-coordinate labeled example costs $n+1$ units. The oracle supplies exact real coordinates; no cost for internally generating a Gaussian real is attributed to the learner. There is no floor, digit-extraction primitive, arbitrary real advice, optimization oracle, expectation oracle or decision oracle for general properties of real numbers. Uniformity means the same finite program works for all $n,t,f$, with no length-dependent constants or advice.
--
--   The output is a finite acyclic arithmetic-and-comparison circuit on $n$ real inputs, built from the same operations, Boolean choices and sign tests. Constants may be stored real values computed during training. It must define a total $\{-1,+1\}$-valued predictor on every real input, with each division guarded when its denominator vanishes. Output writing and each stored real coefficient are charged one unit per written item. Evaluation cost is the number of circuit operations; it is included in the resource measure. Such circuits give measurable predictors and need no further examples or target access after training. There is no requirement that the output be a halfspace, and no fixed polynomial degree or circuit-size restriction beyond the stated time bound.
--
--   For a learner $A$, let $\tau_A(n,t)$ be the supremum over every allowed target, sample history and coin history of its training cost plus the evaluation cost of its output circuit, with nontermination or invalid output charged infinite cost. This exact-real arithmetic model is an explicitly stated convention completing the source’s continuous-example interface. It does not assert a theorem translating arbitrary real computations to the bit model. Exact Gaussian examples have no finite binary representation in general, and the 2014 question specifies neither a rounding oracle nor a coordinate-bit budget. A separate bit-complexity variant would need those definitions and a proof that rounding preserves the learning guarantee for arbitrary measurable targets. Numerical rounding is therefore not silently included as a free primitive in the present arithmetic target.
--
--   Prove in Lean that a single learner achieves the stated excess error with probability at least $2/3$ within the joint training and evaluation bound $Kn^{C\log_2 t}$. A refutation must exclude every proposed learner and pair of constants on the stated Gaussian model.
-- source:
--   TCS-4592, Quasipolynomial accuracy exponent for Gaussian agnostic halfspace learning, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4592. Adam Klivans; Pravesh Kothari Embedding Hard Learning Problems Into Gaussian Space, APPROX/RANDOM 2014, LIPIcs 28, pp. 793–809; p. 794 defines affine halfspaces, Definition 4 specifies deterministic target functions and L¹ loss, Theorem 8 gives the sparse-LPN reduction, Question 3 on p. 806 asks optimal time and the particular n^{O(log(1/epsilon))} possibility https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.793. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Gaussian.lean (Atlas500.B.tcs4592).

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical

theorem TCS500.Atlas.TCS4592 :
    Atlas500.B.tcs4592 := by sorry
