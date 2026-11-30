-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhModel.hhTestBound_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:55:52.287628+00:00
-- url     : https://prove2.me/submissions/ca3078a9-89c2-4c74-a343-d6be0b3886f9

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
import Theorems.hex_31.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_testPoly_line
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_testDeg_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhModel
theorem _root_.solution (hh : RP Unit 2 → ℝ) : HhTestBound 1 hh ↔ hh (X ((), 1) ^ 2) ≤ Real.log 3 := by
  rw [HhTestBound, testPoly_line, testDeg_line]
  norm_num [dimX]
  constructor <;> intro h <;> linarith
end GlobalTheory.CompanionTheory.Ar.Top.HhModel
