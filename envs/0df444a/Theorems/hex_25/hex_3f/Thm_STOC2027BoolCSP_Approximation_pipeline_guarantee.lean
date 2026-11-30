-- Prove2me | Theorems.hex_25.hex_3f.Thm_STOC2027BoolCSP_Approximation_pipeline_guarantee
-- name    : STOC2027BoolCSP.Approximation.pipeline_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:44.996146+00:00
-- url     : https://prove2.me/theorems/253f925e-7718-593b-ae89-81b0afc5af40
-- title:
--   Finite-bit pipeline achieves $(\\alpha_k-\\varepsilon)\\,\\mathrm{OPT}$
-- statement:
--   Fix $k\ge5$ and write $\alpha_k=(k+1)/2^k$. Suppose three numerical components are given:
--
--   1. a solver that, for every normalized instance $C$ of signed $k$-conjunctions and every rational $0<\tau\le1$, returns a rational matrix $G$ feasible for the relaxation (5) with $f(G)\ge\mathrm{SDP}-\tau$ (the guarantee (32));
--   2. a factorizer that, for every rational positive semidefinite $N\times N$ matrix $B$ with unit diagonal and every rational $0<\mu\le1$, returns a rational $\tilde A$ with $\|\tilde A-H^{1/2}\|_{\mathrm{op}}\le\mu$, where $H=\delta B+(1-\delta)I_N$ and $\delta=\pi/(k+1)$ (Lemma 7.2);
--   3. a sampler that, for every $b\ge2$, maps $b$ unbiased bits to a rational $\tilde Z_b$ whose law admits a coupling with $Z\sim N(0,1)$ satisfying $\mathbb E|Z-\tilde Z_b|\le20\sqrt b\,2^{-b}$, with independent calls coupled independently (Lemma 7.3).
--
--   Let $I$ be a Boolean Max-$k$-CSP instance on $n$ variables with nonnegative rational weights, let $\varepsilon>0$ be rational, let $L$ be the bit length of the request $(I,\varepsilon)$ and $p=\max(0,\lceil\log_2(1/\varepsilon)\rceil)$, and let $R=8c(c+k+9)(1+L+p)^2$ with $c=1+k2^k$. Run the finite-bit pipeline of Sections 2 and 7.4 (conjunction expansion, normalization, the solver with $\tau=\nu=\min(\varepsilon,1)2^{-k}/2$, the factor of the shared block, $N$ sampler calls on consecutive tape blocks, exact rational scores $\tilde S=\tilde A\tilde Z$, and $x_i=\operatorname{sgn}(\tilde S_i)\operatorname{sgn}(\tilde S_0)$) on a tape $s\in\{0,1\}^R$. Then every output has exactly $n$ bits, and
--   $$\frac{1}{2^R}\sum_{s\in\{0,1\}^R}\mathrm{val}_I\bigl(x(s)\bigr)\ \ge\ (\alpha_k-\varepsilon)\,\mathrm{OPT}(I).$$
--
--   This is the approximation guarantee of Theorem 1.1 separated from its machine implementation: combined with machines computing the three components within polynomial time, it yields Theorem 1.1.
--
--   **Formalization Note** The pipeline is `pipelineOut` of the definition file `STOC2027BoolCSP_Approximation_Pipeline`, with the three components as function parameters; the factor accuracy is $\mu=\nu^2/(32N^3)$ and each sample uses $b=8(\lfloor\log_2N\rfloor+1+p+k+8)$ bits.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Theorem 1.1 (p. 1) with its proof in Sections 2, 6 and 7.4 (pp. 5-19, eqs (4), (6), (28)-(32), (37)-(38))

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open MeasureTheory ProbabilityTheory

namespace STOC2027BoolCSP.Approximation

/-- Theorem 1.1, analytic part (Sections 2, 6 and 7.4, printed pp. 5–19): for `k ≥ 5`, let
`solve`, `factor` and `samp` be any components meeting the specifications of (32) (feasible,
`τ`-optimal rational SDP solutions of normalized instances), Lemma 7.2 (`‖Ã − H^{1/2}‖_op ≤ μ`)
and Lemma 7.3 (the coupling of the `b`-bit sampler with a standard normal). Then for every
Boolean Max-`k`-CSP instance `I` with nonnegative rational weights and every rational `ε > 0`,
the finite-bit pipeline outputs `n` bits on every tape, and its average value over all
`2^R` tapes, `R = randPoly k (1 + L + p)`, is at least `(α_k − ε) OPT(I)`. -/
theorem pipeline_guarantee (k : ℕ) (hk : 5 ≤ k)
    (solve : (C : ConjInstance k) → ℚ → Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ)
    (factor : (N : ℕ) → Matrix (Fin N) (Fin N) ℚ → ℚ → Matrix (Fin N) (Fin N) ℚ)
    (samp : (b : ℕ) → (Fin b → Bool) → ℚ)
    (hsolve : ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
      C.Feasible (ratToReal (solve C τ)) ∧
        C.sdpValue - τ ≤ C.objective (ratToReal (solve C τ)))
    (hfactor : ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ), (ratToReal B).PosSemidef →
      (∀ i, B i i = 1) → ∀ μ : ℚ, 0 < μ → μ ≤ 1 →
        opNorm (ratToReal (factor N B μ) - psdSqrt (scoreCov k (ratToReal B))) ≤ μ)
    (hsamp : ∀ b : ℕ, 2 ≤ b →
      ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
        π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = seedLaw b (samp b) ∧
        Integrable (fun p : ℝ × ℝ => |p.1 - p.2|) π ∧
        ∫ p, |p.1 - p.2| ∂π ≤ 20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)) ∧
        ∀ N : ℕ,
          (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).1) =
              Measure.pi (fun _ : Fin N => gaussianReal 0 1) ∧
          (Measure.pi fun _ : Fin N => π).map (fun ω j => (ω j).2) =
              Measure.pi (fun _ : Fin N => seedLaw b (samp b)) ∧
          ∀ j : Fin N, ∫ ω, |(ω j).1 - (ω j).2| ∂(Measure.pi fun _ : Fin N => π) ≤
              20 * Real.sqrt b * (2 : ℝ) ^ (-(b : ℤ)))
    (I : Instance) (ε : ℚ) (hI : I.IsMaxkCSP k) (hε : 0 < ε) :
    (∀ tape : List Bool, (pipelineOut k solve factor samp I ε tape).length = I.n) ∧
    (alpha k - ε) * I.opt ≤
      (∑ s : Fin ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) → Bool,
          I.val (decodeAssignment I.n (pipelineOut k solve factor samp I ε (List.ofFn s)))) /
        2 ^ ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) := by
  sorry

end STOC2027BoolCSP.Approximation
