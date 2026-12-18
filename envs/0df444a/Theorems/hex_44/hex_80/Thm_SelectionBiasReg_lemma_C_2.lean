-- Prove2me | Theorems.hex_44.hex_80.Thm_SelectionBiasReg_lemma_C_2
-- name    : SelectionBiasReg.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:23.403589+00:00
-- url     : https://prove2.me/theorems/4480e652-ea7e-558d-80c8-6329ebf08a90
-- title:
--   Lemma C.2 — $F\times S_\eta\times D\times Q_{\ge0}$ satisfies Condition 1
-- statement:
--   Let $\eta\in(0,1)$, $S_\eta$ be the selectors with values in $[\eta,1]$ and $Q_{\ge0}$ the noise densities supported in $\mathbb R_{\ge0}$ and positive on $(0,1)$. Then for any class $F$ of measurable regressors and any class $D$ of covariate laws, $\Theta_0=F\times S_\eta\times D\times Q_{\ge0}$ satisfies Condition 1.
--
--   Differences from the source:
--   - generalization: $F$ and $D$ nonempty, every $D^\star\in D$ with a density and $\mathrm{supp}(D^\star)=\mathcal X$ → any class $F$ of measurable regressors and any class $D$ of probability measures; reason: the proof uses none of these; specializes to the paper's construction
--   - encoding: $S_\eta=\{s:\mathcal X\times\mathbb R\to[\eta,1]\}$ → the jointly measurable such $s$; reason: Definition 4 requires measurable selectors
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.2, p. 56

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.2** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Lemma C.2, p. 56).
In the construction of the proof of Theorem 5.1 — `η ∈ (0, 1)`, any class `F` of measurable
regressors, `S_η = {s : X × ℝ → [η, 1]}`, `Q_{≥0} = {Q : supp(Q) ⊆ ℝ≥0, Q(t) > 0 ∀ t ∈ (0, 1)}`
and a class `D` of covariate laws — `Θ₀ := F × S_η × D × Q_{≥0}` satisfies Condition 1.

**Formalization Note.** `S_η` consists of the jointly measurable `[η, 1]`-valued selectors
(Definition 4's standing assumption). The paper takes `F` and `D` nonempty and every `D⋆ ∈ D` with
a density and `supp(D⋆) = X`; the proof uses none of these, and the lemma is stated for every class
`F` of measurable regressors and every class `D` of probability measures (a generalization). -/
theorem lemma_C_2 {X : Type*} [MeasurableSpace X] (η : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (D : Set (Measure X))
    (hD : ∀ μ ∈ D, IsProbabilityMeasure μ) :
    Condition1 (cartesian F (selectorsEta η) D noisesNonneg) := by sorry

end SelectionBiasReg
