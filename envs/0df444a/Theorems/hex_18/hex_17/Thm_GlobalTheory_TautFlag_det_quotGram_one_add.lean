-- Prove2me | Theorems.hex_18.hex_17.Thm_GlobalTheory_TautFlag_det_quotGram_one_add
-- name    : GlobalTheory.TautFlag.det_quotGram_one_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:33.016025+00:00
-- url     : https://prove2.me/theorems/181774a1-c1ee-5157-aeb3-1f11d5507ed1
-- title:
--   Taut Flag: det quot Gram one add
-- statement:
--   The Taut Flag construction uses the det quot Gram one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L63-L78

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TautFlag
variable {σ : ℤ →+* ℂ}

theorem GlobalTheory.TautFlag.det_quotGram_one_add (b : ℂ) :
    (quotGram (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => ((1 + ‖b‖ ^ 2 : ℝ) : ℂ))
      (Matrix.of fun (_ _ : Fin 1) => b) (Matrix.of fun (_ _ : Fin 1) => starRingEnd ℂ b) 1)).det =
      (((1 + ‖b‖ ^ 2)⁻¹ : ℝ) : ℂ) := by sorry
