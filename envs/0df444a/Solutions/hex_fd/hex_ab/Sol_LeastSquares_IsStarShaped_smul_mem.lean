-- Prove2me | solution 1 for LeastSquares.IsStarShaped.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:43.211719+00:00
-- url     : https://prove2.me/submissions/74a0810c-2458-43d5-8f2c-4e975861dc5f

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
namespace IsStarShaped
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α • h ∈ H :=
  hH.2 h hh α hα0 hα1
end IsStarShaped
end LeastSquares
