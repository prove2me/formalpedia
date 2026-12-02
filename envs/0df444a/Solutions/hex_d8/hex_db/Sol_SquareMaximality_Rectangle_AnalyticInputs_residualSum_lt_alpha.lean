-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.residualSum_lt_alpha
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:26.119147+00:00
-- url     : https://prove2.me/submissions/88429a05-01d4-4e56-9122-defcff517b93

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution {a t u : ℕ}
    (ha : 0 < a) (hat : a ≤ t) (htu : t < u) :
    residualSum h.residual a t u < h.alpha := by
  exact lt_trans (h.residualInterval_lt_one_thirtysecond ha hat htu)
    h.one_thirtysecond_lt_alpha
end SquareMaximality.Rectangle.AnalyticInputs
