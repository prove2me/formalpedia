-- Prove2me | Theorems.hex_24.hex_27.Thm_STOC2027BoolCSP_Approximation_Raw_pipeline_polytime
-- name    : STOC2027BoolCSP.Approximation.Raw.pipeline_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:52:31.089809+00:00
-- url     : https://prove2.me/theorems/24274c98-9348-4fc2-8522-9be98175ecc7
-- title:
--   Pipeline of Section 7 in polynomial time with random-bit budget
-- statement:
--   The randomized algorithm of Section 7, viewed as a polynomial-time computation on bit strings with an explicit random-bit budget.
--
--   Fix $k \ge 5$. There are a budget function $B$ from bit strings to natural numbers and a deterministic map $F$ on bit strings such that:
--
--   1. the map $w \mapsto \mathrm{cnt}(B(w))\,w$ (the binary count code of $B(w)$ followed by $w$) is computable in polynomial time by a multi-tape Turing machine;
--   2. $F$ is computable in polynomial time by a multi-tape Turing machine;
--   3. for every Max-$k$-CSP instance $I$ with nonnegative rational weights and every rational $\varepsilon > 0$, writing $w = \mathrm{code}(I,\varepsilon)$, $L = |w|$ and $p = \lceil \log_2(1/\varepsilon)\rceil^+$,
--   $$B(w) = R_k(1 + L + p),$$
--   where $R_k$ is the random-bit polynomial of the pipeline, and for every random tape $\tau$ of exactly $B(w)$ bits,
--   $$F\big(\mathrm{bridge}(w,\tau)\big) = \mathrm{out}_k(I,\varepsilon,\tau),$$
--   the output of the concrete pipeline (conjunction expansion, normalization, the ellipsoid solver of (32), the score factor of Lemma 7.2, the sampler of Lemma 7.3, and the sign rounding).
--
--   Here $\mathrm{bridge}(w,\tau)$ is the doubled copy of $w$, a separator, and the bits of $\tau$ in reverse order. With the coin bridge this yields the polynomial-time randomized bit machine of Theorem 1.1.
--
--   **Formalization Note** Polynomial time is complexitylib's `Turing.MultiTapeTM.ComputableInPolyTime` with the identity encoding of bit strings; `bridgeCountCode` and `bridgeInput` are those of the coin bridge.
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (Implementation, pp. 12-16)

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- The pipeline of Section 7 as a polynomial-time computation on bit strings: a random-bit
budget `B` (with its count code computable in polynomial time) equal to `randPoly k` of the input
size on every request, and a deterministic polynomial-time map `F` which, on the doubled request
followed by the random tape, outputs the pipeline's assignment. -/
theorem pipeline_polytime (k : ℕ) (hk : 5 ≤ k) :
    ∃ (B : List Bool → ℕ) (F : List Bool → List Bool),
      ComputableInPolyTime (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode (B w) ++ w)
        (Function.Embedding.refl _) (Function.Embedding.refl _) ∧
      ComputableInPolyTime F (Function.Embedding.refl _) (Function.Embedding.refl _) ∧
      ∀ (I : Instance) (ε : ℚ), I.IsMaxkCSP k → 0 < ε →
        B (requestCode I ε) = (randPoly k).eval (1 + (requestCode I ε).length + precBits ε) ∧
        ∀ tape : List Bool, tape.length = B (requestCode I ε) →
          F (HypergraphUnreliability.FPRAS.bridgeInput (requestCode I ε) tape) =
            pipelineOut k (fun C τ => SDPSolver.sdpSolve C τ) (scoreFactor k)
              Sampler.sampleOut I ε tape := by sorry

end STOC2027BoolCSP.Approximation.Raw
