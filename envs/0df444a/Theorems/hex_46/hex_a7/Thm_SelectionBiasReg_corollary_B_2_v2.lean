-- Prove2me | Theorems.hex_46.hex_a7.Thm_SelectionBiasReg_corollary_B_2_v2
-- name    : SelectionBiasReg.corollary_B_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:59:19.044911+00:00
-- url     : https://prove2.me/theorems/46a7515d-1607-5917-9e92-51461cec9d2f
-- title:
--   Corollary B.2 — internal cover $N\subseteq\Theta$ with $|N|\le M(\varepsilon)$ at TV radius $2\varepsilon$
-- statement:
--   Under the hypotheses of Theorem B.1 (covering numbers taken over covers contained in the class being covered), for every joint class $\Theta\subseteq F\times S\times D\times Q$ there is a finite $N\subseteq\Theta$ with $|N|\le M(\varepsilon)$ such that every $\theta\in\Theta$ has some $\bar\theta\in N$ with $d_{TV}(C_\theta,C_{\bar\theta})\le2\varepsilon$.
--
--   Differences from the source:
--   - reading: $|N|\le M(\varepsilon)$, the size of Theorem B.1's cover → $|N|$ at most the TV covering number of the family and at most $N_FN_SN_DN_Q$; reason: both quantities the paper calls $M(\varepsilon)$ are bounded
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
--   - encoding: feature space $\mathcal X\subseteq\mathbb R^d$ (the reference law $\mu$ lives on $\mathbb R^d\times\mathbb R$) → $\mathcal X=\mathbb R^d$; reason: a class on $\mathcal X\subseteq\mathbb R^d$ embeds by extending every regressor and selector by one fixed function off $\mathcal X$ and every law by zero mass there; distances, covering numbers and censored laws are unchanged
--   - encoding: $\sigma$-smoothness $P(z)\le\mu_0(z)/\sigma$ on $\mathrm{supp}(P)$ → $P(A)\le\mu_0(A)/\sigma$ for measurable $A$; reason: same condition for laws with densities
--   - correction: covering numbers of Theorem B.1 and of the family of censored laws → least sizes of covers contained in the class being covered (`coverNumIn`); reason: this is the paper's notion ("a finite subset of a class", p. 20) and the cover built in the proof of Theorem B.1 consists of censored laws of tuples of $F\times S\times D\times Q$; the superseded formalization allowed arbitrary cover elements, and a single element that is not a probability measure is at formal total-variation distance $0$ from every law, which forced $|N|\le1$
--
--   **Formalization Note.** This statement supersedes `SelectionBiasReg.corollary_B_2`, which is false as formalized because `coverNum` admits cover elements outside the class. Here every covering number is `coverNumIn` of `Def_SelectionBiasReg_Regularity_v2`. Nothing else is changed.
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Corollary B.2, p. 55

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_71.hex_a3.Def_SelectionBiasReg_Regularity_v2
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Corollary B.2 (Internal cover for a joint concept class)** (Kher, Lee, Mehrotra and
Zampetakis, arXiv:2609.38608v1, Corollary B.2, p. 55). Under the hypotheses of Theorem B.1, fix
any joint concept class `Θ ⊆ F × S × D × Q`. There is a finite set `N ⊆ Θ` with `|N| ≤ M(ε)` such
that for every `θ ∈ Θ` some `θ̄ ∈ N` satisfies `d_TV(C_θ, C_θ̄) ≤ 2ε`.

**Formalization Note.** `M(ε)` is the size of the TV `ε`-cover of `C(F, S, D, Q)` of Theorem B.1;
both readings of the bound are stated: `|N|` is at most the TV covering number of the family at
scale `ε` and at most `N_F · N_S · N_D · N_Q`. All covering numbers are `coverNumIn`: covers
are finite subsets of the class being covered, as in the paper (p. 20) and in the proof of
Theorem B.1, whose cover of the family consists of censored laws of tuples of
`F × S × D × Q`. This is the only difference from the superseded
`SelectionBiasReg.corollary_B_2`, whose `coverNum` allowed arbitrary cover elements; a single
element that is not a probability measure is at `tvDist` `0` from every law, which forced
`|N| ≤ 1`. -/
theorem corollary_B_2_v2 {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η < 1) (hL : 0 < LQ) (μ : Measure (Rd d × ℝ))
    [IsProbabilityMeasure μ] (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ))
    (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ)) (hcl : ClassesWF F S D Q)
    (hF : coverNumIn (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNumIn (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNumIn tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNumIn tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) (Θ : Set (Tuple (Rd d))) (hΘ : Θ ⊆ cartesian F S D Q) :
    ∃ N : Finset (Tuple (Rd d)), (↑N : Set (Tuple (Rd d))) ⊆ Θ ∧
      (N.card : ℕ∞) ≤ coverNumIn tvDistE ε (Tuple.law '' cartesian F S D Q) ∧
      (N.card : ℕ∞) ≤ coverNumIn (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNumIn (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNumIn tvDistE (η / 24 * ε) D * coverNumIn tvDistQ (η * ε / 48) Q ∧
      ∀ θ ∈ Θ, ∃ θ' ∈ N, tvDist θ.law θ'.law ≤ 2 * ε := by sorry

end SelectionBiasReg
