-- Prove2me | Theorems.hex_35.hex_21.Thm_RobustTrust_lemma_6
-- name    : RobustTrust.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:24.654806+00:00
-- url     : https://prove2.me/theorems/35219c00-6e8c-5723-98b5-dc88a1d39cb9
-- title:
--   Lemma 6 — 1/R(Π) ≤ MVA(Π) ≤ 1/2, and MVA(Π) = 1/K when R(Π) = K
-- statement:
--   For every row-stochastic $\Pi$ with rank $R(\Pi)\ge2$: $1/R(\Pi)\le\mathrm{MVA}(\Pi)\le1/2$, and if $R(\Pi)=K$ then $\mathrm{MVA}(\Pi)=1/K$.
--
--   Differences from the source:
--   - encoding: constraint (17) D(Π)G = 0 and uninformativeness (14) of ΠG(B) → all rows of ΠG (resp. ΠG(B)) are equal (RowsEqual); reason: the rows of D(Π)G are the differences of rows of ΠG; equivalent conditions
--   - encoding: MVA(Π), Λ(Π) as maxima (attained) → real suprema of the feasible α (MVA over α ∈ [0, 1]); reason: the feasible sets are nonempty and bounded by 1 for K ≥ 1; attainment is not used in the statement
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 6, p. 55 (PDF 56)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 6 (arXiv:2602.09490v3, Lemma 6, p. 55 (PDF 56)). `MVA(Π) ∈ [1/R(Π), 1/2]` with
`R(Π) = rank Π ≥ 2`. If `R(Π) = K`, then `MVA(Π) = 1/K`. -/
theorem lemma_6 {n k : ℕ} (Pm : Matrix (Fin n) (Fin k) ℝ) (hP : IsRowStochastic Pm)
    (hR : 2 ≤ Pm.rank) :
    1 / (Pm.rank : ℝ) ≤ mvaMat Pm ∧ mvaMat Pm ≤ 1 / 2 ∧
      (Pm.rank = k → mvaMat Pm = 1 / (k : ℝ)) := by sorry

end RobustTrust
