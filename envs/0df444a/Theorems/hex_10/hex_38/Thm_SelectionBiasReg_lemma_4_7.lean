-- Prove2me | Theorems.hex_10.hex_38.Thm_SelectionBiasReg_lemma_4_7
-- name    : SelectionBiasReg.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:13.36002+00:00
-- url     : https://prove2.me/theorems/103856b1-3269-588c-93b0-a0ced080a9b2
-- title:
--   Lemma 4.7 — changing only the $X$-marginal preserves total variation
-- statement:
--   Let $D,D'$ be probability measures on $\mathcal X$ and $x\mapsto P_x$ probability measures on $\mathcal Z$. If $C(dx,dz)=D(dx)P_x(dz)$ and $C'(dx,dz)=D'(dx)P_x(dz)$ (same conditional law of $Z$ given $X$), then $d_{TV}(C,C')=d_{TV}(D,D')$.
--
--   Differences from the source:
--   - encoding: $C(x,z)\propto D(x)P_x(z)$ for a family $(P_x)$ → $x\mapsto P_x$ a Markov kernel and $C=D\otimes P$ (`Measure.compProd`); reason: the construction of $C$ presupposes measurability in $x$; same measures
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma 4.7, p. 22

import Mathlib
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma 4.7 (Changing only the X-marginal preserves TV)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Lemma 4.7, pp. 22–23). Let `D, D′` be probability measures on `X` and, for each
`x ∈ X`, let `P_x` be a probability measure on a measurable space `Z`. Let `C, C′` be the
probability measures on `X × Z` with `C(dx, dz) = D(dx) P_x(dz)` and `C′(dx, dz) = D′(dx) P_x(dz)`
(same conditional law of `Z` given `X = x`, different `X`-marginals). Then
`d_TV(C, C′) = d_TV(D, D′)`.

**Formalization Note.** `x ↦ P_x` is a Markov kernel (measurable in `x`, which the paper's
definition of `C` and `C′` presupposes) and `C = D ⊗ P`, `C′ = D′ ⊗ P` are the composition-product
measures; the paper's "densities/masses ∝ D(x) P_x(z)" is the same construction. -/
theorem lemma_4_7 {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (D D' : Measure X)
    [IsProbabilityMeasure D] [IsProbabilityMeasure D'] (P : Kernel X Z) [IsMarkovKernel P] :
    tvDist (D.compProd P) (D'.compProd P) = tvDist D D' := by sorry

end SelectionBiasReg
