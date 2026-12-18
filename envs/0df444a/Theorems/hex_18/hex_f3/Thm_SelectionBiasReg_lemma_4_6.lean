-- Prove2me | Theorems.hex_18.hex_f3.Thm_SelectionBiasReg_lemma_4_6
-- name    : SelectionBiasReg.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:41.69423+00:00
-- url     : https://prove2.me/theorems/18f3df1c-bd6f-5895-a8dc-2dd724ede035
-- title:
--   Lemma 4.6 — $\tfrac12 d_D(\pi,\pi')\le d_{TV}(C_{D,\pi},C_{D,\pi'})\le d_D(\pi,\pi')$
-- statement:
--   For any covariate law $D$ and $\pi=(f,s,Q)$, $\pi'=(f',s',Q')$, the censored laws $C_{D,\pi}=C_{f,s,D,Q}$ and $C_{D,\pi'}$ satisfy
--   $$\tfrac12\,d_D(\pi,\pi')\;\le\;d_{TV}(C_{D,\pi},C_{D,\pi'})\;\le\;d_D(\pi,\pi').$$
--
--   Differences from the source:
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: real-valued discrepancy and TV → both sides compared in $[0,\infty]$; reason: the discrepancy is an extended-nonnegative integral; same values (finite here)
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 4.6, p. 22

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 4.6** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma 4.6, p. 22).
For any covariate law `D` and `π = (f, s, Q)`, `π′ = (f′, s′, Q′)`,
`(1/2) d_D(π, π′) ≤ d_TV(C_{D,π}, C_{D,π′}) ≤ d_D(π, π′)`, where `C_{D,π} = C_{(f,s,D,Q)}`.

**Formalization Note.** `D` is a probability measure, `f, f′` measurable, `s, s′` selection
functions and `Q, Q′` given by Lebesgue probability densities `q, q′` (standing assumptions of
Definition 4). Both inequalities are stated, in `ℝ≥0∞`. -/
theorem lemma_4_6 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f f' : X → ℝ) (s s' : X → ℝ → ℝ) (q q' : ℝ → ℝ) (hf : Measurable f) (hf' : Measurable f')
    (hs : IsSelector s) (hs' : IsSelector s') (hq : IsProbDensity q) (hq' : IsProbDensity q') :
    discrepancy μ f s q f' s' q' / 2 ≤
        ENNReal.ofReal (tvDist (censoredLaw f s μ (noiseLaw q)) (censoredLaw f' s' μ (noiseLaw q'))) ∧
      ENNReal.ofReal (tvDist (censoredLaw f s μ (noiseLaw q)) (censoredLaw f' s' μ (noiseLaw q'))) ≤
        discrepancy μ f s q f' s' q' := by sorry

end SelectionBiasReg
