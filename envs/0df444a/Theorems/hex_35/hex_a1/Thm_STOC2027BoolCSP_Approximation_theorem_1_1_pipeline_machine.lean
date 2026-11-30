-- Prove2me | Theorems.hex_35.hex_a1.Thm_STOC2027BoolCSP_Approximation_theorem_1_1_pipeline_machine
-- name    : STOC2027BoolCSP.Approximation.theorem_1_1_pipeline_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:21:28.993086+00:00
-- url     : https://prove2.me/theorems/35a1be17-2ebe-4ae5-aa90-4e5ca22cd9c7
-- title:
--   Theorem 1.1 (machine): the Section 7 pipeline runs in polynomial time
-- statement:
--   This is the computational half of Theorem 1.1: the concrete randomized algorithm of Section 7 runs on a single finite randomized bit machine in time polynomial in the input length.
--
--   Fix an arity $k \ge 5$. For a Max-$k$-CSP instance $I$ and an accuracy $\varepsilon > 0$, let $L$ be the length of the request code of $(I,\varepsilon)$, let $p$ be the precision length of $\varepsilon$, and put $n_{\mathrm{in}} = 1 + L + p$. Let $R(n_{\mathrm{in}})$ be the number of random bits used by the pipeline (the polynomial `randPoly k`). The pipeline output $\mathrm{out}(I,\varepsilon,s)$ on a random tape $s \in \{0,1\}^{R(n_{\mathrm{in}})}$ is computed by:
--
--   1. expanding $I$ into conjunctions and normalizing the weights (Section 2);
--   2. solving the SDP relaxation to additive accuracy with the rational ellipsoid solver of equation (32);
--   3. computing the rational approximate factor $A$ of the score covariance with error at most $\mu$ in operator norm (Lemma 7.2);
--   4. drawing the Gaussian coordinates by the quantile sampler of Lemma 7.3 from consecutive blocks of the tape, and rounding by the shared-reference signs (Section 7.3).
--
--   The claim is that there are a randomized bit machine $M$ and a polynomial $Q$ with natural coefficients such that, for every instance $I$ with $I$ a Max-$k$-CSP instance, every $\varepsilon > 0$ and every tape $s$,
--
--   $$
--   M \text{ halts on input } \mathrm{code}(I,\varepsilon) \text{ with coins } s \text{ within } Q(n_{\mathrm{in}}) \text{ steps, outputting } \mathrm{out}(I,\varepsilon,s).
--   $$
--
--   Together with the probabilistic guarantee of the pipeline (proved separately), this gives the polynomial-time $(\alpha_k - \varepsilon)$-approximation algorithm of Theorem 1.1.
--
--   **Formalization Note** The machine model is `CoinMachine` with `HaltsWithin`; the pipeline is the definition `pipelineOut` instantiated with the concrete subroutines `SDPSolver.sdpSolve`, `scoreFactor k` and `Sampler.sampleOut`.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16) and Theorem 1.1

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler

namespace STOC2027BoolCSP.Approximation

/-- Theorem 1.1, computational part (Section 7, printed pp. 12–16): for each fixed `k ≥ 5`, one
finite randomized bit machine and a polynomial `Q` such that, on the request code of any Max-`k`-CSP
instance `I` and accuracy `ε > 0` and any random tape of `R = randPoly k (1 + L + p)` bits, the
machine halts within `Q(1 + L + p)` steps with the output of the concrete pipeline (conjunction
expansion, normalization, the rational SDP solver of (32), the rational score factor of Lemma 7.2,
the quantile sampler of Lemma 7.3 on consecutive tape blocks, and the shared-reference signs). -/
theorem theorem_1_1_pipeline_machine (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (Q : Polynomial ℕ),
      ∀ (I : Instance) (ε : ℚ), I.IsMaxkCSP k → 0 < ε →
        ∀ s : Fin ((randPoly k).eval (1 + (requestCode I ε).length + precBits ε)) → Bool,
          Mach.HaltsWithin (requestCode I ε) (List.ofFn s)
            (Q.eval (1 + (requestCode I ε).length + precBits ε))
            (pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
              Sampler.sampleOut I ε (List.ofFn s)) := by sorry

end STOC2027BoolCSP.Approximation
