-- Prove2me | solution 1 for SquareMaximality.Rectangle.Entropy.catalanIntegralTerm_integrable_restrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:04.159302+00:00
-- url     : https://prove2.me/submissions/a8173470-00fe-437d-a06c-ee92952ecb0a

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Theorems.hex_72.hex_04.Thm_SquareMaximality_Rectangle_Entropy_catalanIntegralTerm_continuous

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
namespace SquareMaximality.Rectangle.Entropy
theorem _root_.solution (n : ℕ) :
    Integrable (catalanIntegralTerm n) (volume.restrict (Ioc (0 : ℝ) 1)) := by
  exact ((catalanIntegralTerm_continuous n).continuousOn.integrableOn_compact
    isCompact_Icc).mono_set Ioc_subset_Icc_self
end SquareMaximality.Rectangle.Entropy
