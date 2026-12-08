-- Prove2me | solution 3 for FunctorialResolution.EmbeddedResolution.PrincipalizationRules.outputLevelData_eq_nextLevel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:45:30.686587+00:00
-- url     : https://prove2.me/submissions/1da73772-2fc2-4a90-84d3-6d6b6da1d96d

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationRules
theorem solution (B : PrincipalizationRules.{u}) (n : ℕ) :
    B.outputLevelData n = B.nextLevel (B.inputLevelData n) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold B.outputLevelData; try unfold B.nextLevel; try unfold B.inputLevelData; first | rfl | omega | ring | norm_num | simp_all | grind)
