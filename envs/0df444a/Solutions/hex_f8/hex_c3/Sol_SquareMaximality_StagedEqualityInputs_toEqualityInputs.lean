-- Prove2me | solution 1 for SquareMaximality.StagedEqualityInputs.toEqualityInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:13:58.585676+00:00
-- url     : https://prove2.me/submissions/7c12eed6-21bb-4157-8400-1c667acbfd52

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Theorems.hex_83.hex_8b.Thm_SquareMaximality_Boundary_componentwiseHullInputs_of_canonical
import Theorems.hex_04.hex_c8.Thm_SquareMaximality_Boundary_normalizedHullPenalty_of_componentwise
import Theorems.hex_32.hex_84.Thm_SquareMaximality_Rectangle_Concrete_Inputs_rectangularAreaPenalty
import Theorems.hex_0e.hex_a6.Thm_SquareMaximality_Rectangle_Concrete_Inputs_strictRectangularAreaPenalty
import Theorems.hex_6e.hex_71.Thm_SquareMaximality_Rectangle_Kernel_Inputs_rectangularAreaPenalty
import Theorems.hex_90.hex_cc.Thm_SquareMaximality_Rectangle_Kernel_Inputs_strictRectangularAreaPenalty
import Theorems.hex_4d.hex_5c.Thm_SquareMaximality_Rectangle_Trapezoid_DeterminantalInputs_rectangularAreaPenalty
import Theorems.hex_74.hex_df.Thm_SquareMaximality_Rectangle_Trapezoid_DeterminantalInputs_strictRectangularAreaPenalty


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.StagedEqualityInputs
variable {κ : ℝ}
namespace SquareMaximality.StagedEqualityInputs
theorem _root_.solution (h : StagedEqualityInputs κ) : EqualityInputs κ where
  rectangularPenalty := Rectangle.Kernel.Inputs.rectangularAreaPenalty
    (StagedEqualityInputs.rectangle h)
  hullPenalty := Boundary.normalizedHullPenalty_of_componentwise
    (Boundary.componentwiseHullInputs_of_canonical (StagedEqualityInputs.hull h))
  strictRectangularPenalty := Rectangle.Kernel.Inputs.strictRectangularAreaPenalty
    (StagedEqualityInputs.rectangle h)
end SquareMaximality.StagedEqualityInputs
