-- Prove2me | Theorems.hex_2b.hex_f3.Thm_PrivPrivSPA_frontier_value_decomposition
-- name    : PrivPrivSPA.frontier_value_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:59:04.503603+00:00
-- url     : https://prove2.me/theorems/2bf3d009-ac75-5aff-b8fc-aa092f0c3204
-- title:
--   Common and single-active components of each tie-weighted prior
-- statement:
--   If a symmetric prior has only common or single-active profiles and positive probability of a noncommon profile, each designated-winner prior splits as $$\widehat\lambda^{(i)}=q C+(1-q)D_i.$$ The common law $C$ has equal values and mean $c$, and $D_i$ concentrates on $i$ alone having a positive value, of mean $d>0$ independent of $i$. Hence $\overline{\mathrm{WEL}}=qc+(1-q)d$.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, pp. 31–32, common and single-active components and price calibration for Theorem 5.1. Adapted construction.

import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.frontier_value_decomposition {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.CommonOrSinglePositive)
    (hnc : ¬ ∀ v ∈ P.pmf.support, ∀ i j, v i = v j) :
    ∃ (q c d : ℝ) (C : Measure (Fin N → ℝ)) (D : Fin N → Measure (Fin N → ℝ)),
      IsProbabilityMeasure C ∧ (∀ i, IsProbabilityMeasure (D i)) ∧
      0 ≤ q ∧ q < 1 ∧ 0 ≤ c ∧ c ≤ P.vbar ∧ 0 < d ∧ d ≤ P.vbar ∧
      P.welMax = q*c+(1-q)*d ∧
      (∀ i, tieWeightedLaw P i = ENNReal.ofReal q • C + ENNReal.ofReal (1-q) • D i) ∧
      (∀ᵐ v ∂C, (∀ i j, v i = v j) ∧ ∀ i, v i ∈ Set.Icc 0 P.vbar) ∧
      (∀ i, ∫ v, v i ∂C = c) ∧
      (∀ i, ∀ᵐ v ∂D i, (0 < v i ∧ v i ≤ P.vbar) ∧ ∀ j ≠ i, v j = 0) ∧
      (∀ i, ∫ v, v i ∂D i = d) := by sorry
