-- Prove2me | solution 1 for UnitaryProducts.PaperProof.first_bound_collect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:08.997167+00:00
-- url     : https://prove2.me/submissions/2ed372a9-da0b-4929-b02f-0faf4c5f62b1

module
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_b9.hex_35.Def_UnitaryProducts_PaperProof_ProductCoefficients
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Filter
open scoped Topology
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w E L M : ℝ) :
    uniform_c0 w * (walkLogSlope w * E) +
      (1 / 24 + frameBound w) *
        (walkLogSlope w * M + L ^ 2 / Real.cos (w / 4) ^ 2) +
      (uniform_c1 w + 2 * frameLip w) * (walkLogSlope w * L) ^ 2 =
    uniform_c0 w * walkLogSlope w * E + walkUniformSecond w * M +
      (walk_square w -
        (2 * frameLip w * walkLogSlope w +
          (frameBound w - frameBound 0) * walkLogSlope w ^ 2) +
        2 * frameLip w * walkLogSlope w ^ 2) * L ^ 2 := by
  dsimp [walkUniformSecond, walk_square]
  ring
end UnitaryProducts.PaperProof
