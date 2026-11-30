-- Prove2me | solution 1 for LeastSquares.l1_covering_implies_empirical_covering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:59.27377+00:00
-- url     : https://prove2.me/submissions/36f94d48-bf05-4654-9985-e92bb552eaf6

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Theorems.hex_21.hex_ab.Thm_LeastSquares_empiricalNorm_le_l1norm_of_columnNormBound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin d))} {T : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hT : ∀ θ ∈ S, ∃ θ' ∈ T, l1norm (θ - θ') ≤ ε) :
    ∀ θ ∈ S, ∃ θ' ∈ T, empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ') (x i)) ≤ ε := by
  intro θ hθ
  obtain ⟨θ', hθ'_mem, hθ'_dist⟩ := hT θ hθ
  use θ'
  constructor
  · exact hθ'_mem
  · calc empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ') (x i))
        ≤ l1norm (θ - θ') := empiricalNorm_le_l1norm_of_columnNormBound x (θ - θ') hcol hn
      _ ≤ ε := hθ'_dist
end LeastSquares
