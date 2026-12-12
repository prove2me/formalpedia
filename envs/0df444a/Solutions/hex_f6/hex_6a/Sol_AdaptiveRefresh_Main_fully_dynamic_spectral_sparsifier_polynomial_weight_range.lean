-- Prove2me | solution 1 for AdaptiveRefresh.Main.fully_dynamic_spectral_sparsifier_polynomial_weight_range
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T01:30:20.255654+00:00
-- url     : https://prove2.me/submissions/b9b4a0fd-0ead-4bbb-80c0-dfbeda6b5b75
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d1.hex_55.Thm_AdaptiveRefresh_Main_Reduction_dynamic_uniform_degree_expander_decomposition
import Theorems.hex_77.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_fully_dynamic_unweighted_from_expanders
import Theorems.hex_b5.hex_97.Thm_AdaptiveRefresh_Main_Reduction_fully_dynamic_weighted_from_unweighted
import Theorems.hex_67.hex_fb.Thm_AdaptiveRefresh_Main_Reduction_fully_dynamic_with_polynomial_insertions
import Theorems.hex_b6.hex_50.Thm_AdaptiveRefresh_Main_Reduction_decremental_expander_sparsification
import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction MeasureTheory

theorem solution (h r : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound r n G →
        PolynomialWeightRange r n G → T ≤ (n + m + 2) ^ h → Measurable S →
        (∀ (hist : History) (id u v : ℕ) (w : ℝ),
          S hist = ([0,id,u,v],[w]) →
          (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ w ∧ w ≤ ((max 2 n : ℕ) : ℝ) ^ r) →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m r T ε G false S (SpectralApprox n ε) ω} := by
  have unweighted := fully_dynamic_unweighted_from_expanders dynamic_uniform_degree_expander_decomposition decremental_expander_sparsification
  have weighted := fully_dynamic_weighted_from_unweighted unweighted
  exact fully_dynamic_with_polynomial_insertions weighted h r c hc
