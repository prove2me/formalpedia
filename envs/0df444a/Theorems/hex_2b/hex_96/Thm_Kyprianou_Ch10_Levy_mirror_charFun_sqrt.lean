-- Prove2me | Theorems.hex_2b.hex_96.Thm_Kyprianou_Ch10_Levy_mirror_charFun_sqrt
-- name    : Kyprianou.Ch10.Levy.mirror_charFun_sqrt
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T05:05:15.678072+00:00
-- url     : https://prove2.me/theorems/2b965349-3e4e-503c-ba03-ef634a0b08e4
-- title:
--   Characteristic function of the mirrored marginal under the corrected Gaussian variance
-- statement:
--   Let $T$ be a branching mechanism parameter set and let $\nu$ be the embedded jump measure on $\mathbb{R}$ obtained by pushing $T.jumps$ forward along the inclusion $\mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$, assumed to be a L\u00e9vy measure, with mirror $\nu^{-} = \nu \circ (x \mapsto -x)^{-1}$ also a L\u00e9vy measure. Let $X$ be a process on a probability space whose marginals have the L\u00e9vy--Khintchine characteristic function $\mathbb{E}[e^{i\xi X_t}] = \exp(t \cdot \psi_{(\mathrm{drift}, \sigma^2, \nu)}(\xi))$, where $\sigma^2 = T.\mathrm{gaussianVariance}$ is the corrected Gaussian variance (the identity supplied by the corrected L\u00e9vy--It\u00f4 decomposition with $\sigma = \sqrt{T.\mathrm{gaussianVariance}}$, B1$'$). Then the mirrored marginal $-X_t$ has characteristic function $\mathbb{E}[e^{i\xi (-X_t)}] = \exp(t \cdot \psi_{(-\mathrm{drift}, \sigma^2, \nu^{-})}(\xi))$ for every $t \ge 0$ and $\xi$. The proof is the characteristic function of a negated variable (evaluating at $-\xi$) together with the pure-analysis mirror identity $\psi_T(-\xi) = \psi_{T'}(\xi)$ for the mirrored triple $T' = (-\mathrm{drift}, \sigma^2, \nu^{-})$. This is the F1$'$ step of the Laplace identification in the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10; it is what makes the spectrally-negative mgf theorem applicable to the mirrored law on the corrected triple.
--
--   **Formalization Note** The process $X$ is taken as a hypothesis together with its characteristic-function identity `hChar` (exactly the B1$'$ conclusion for $X = X_{\mathrm{gauss}} + X_{\mathrm{large}} + X_{\mathrm{small}}$); $\psi$ is `Kyprianou.Ch01.levyTripleExponent`; the mirrored triple is $\langle -T.\mathrm{drift}, T.\mathrm{gaussianVariance}, \nu^{-}, h_{\nu^{-}} \rangle$.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F1), Levy-Khintchine existence; corrected triple from B1-prime (corrected_apply_sqrt).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.mirror_charFun_sqrt
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (fun ω => -(X t ω))) ξ =
      Complex.exp ((((t : ℝ) : ℂ)) *
        Kyprianou.Ch01.levyTripleExponent
          ⟨-T.drift, T.gaussianVariance,
            (T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg, hνm⟩ ξ) := by
  sorry
