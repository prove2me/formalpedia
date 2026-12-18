-- Prove2me | Theorems.hex_25.hex_7c.Thm_RobustTrust_lemma_5
-- name    : RobustTrust.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:22.111179+00:00
-- url     : https://prove2.me/theorems/257cd428-c0ef-521c-8e5b-d04670499c70
-- title:
--   Lemma 5 — MVA(Π) equals the LP value Λ(Π)
-- statement:
--   For every row-stochastic $N\times K$ matrix $\Pi$ ($N\ge1$), $\mathrm{MVA}(\Pi)=\Lambda(\Pi)$.
--
--   Differences from the source:
--   - encoding: constraint (17) D(Π)G = 0 and uninformativeness (14) of ΠG(B) → all rows of ΠG (resp. ΠG(B)) are equal (RowsEqual); reason: the rows of D(Π)G are the differences of rows of ΠG; equivalent conditions
--   - encoding: MVA(Π), Λ(Π) as maxima (attained) → real suprema of the feasible α (MVA over α ∈ [0, 1]); reason: the feasible sets are nonempty and bounded by 1 for K ≥ 1; attainment is not used in the statement
--   - encoding: Π the adviser's N × K information matrix (N = |Ω| ≥ 1) → any row-stochastic Π : Matrix (Fin n) (Fin k) ℝ with 0 < n; reason: rows are states; n ≥ 1 excludes the empty matrix, for which both sides are undefined
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 5, p. 54 (PDF 55)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 5 (arXiv:2602.09490v3, Lemma 5, p. 54 (PDF 55)). `MVA(Π) = Λ(Π)` for the adviser's
information as a row-stochastic `N × K` matrix `Π`. -/
theorem lemma_5 {n k : ℕ} (hn : 0 < n) (Pm : Matrix (Fin n) (Fin k) ℝ)
    (hP : IsRowStochastic Pm) : mvaMat Pm = lambdaLP Pm := by sorry

end RobustTrust
