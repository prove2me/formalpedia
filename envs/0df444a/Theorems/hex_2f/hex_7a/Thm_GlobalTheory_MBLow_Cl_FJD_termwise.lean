-- Prove2me | Theorems.hex_2f.hex_7a.Thm_GlobalTheory_MBLow_Cl_FJD_termwise
-- name    : GlobalTheory.MBLow.Cl.FJD.termwise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:03:58.547414+00:00
-- url     : https://prove2.me/theorems/2f7ad769-31b3-551a-a412-805f77984955
-- title:
--   FJD: termwise
-- statement:
--   The FJD construction uses the termwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierJacobiExpansionFderivTermwise.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierJacobiExpansionFderivTermwise.lean#L28-L47

import Mathlib
import Definitions.hex_de.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharBlockPeriodMatrixFourierJacobiExpansion
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharEntireNeZeroAutomorphy
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ec.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierJacobiExpansionFderivTermwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.FJD
open GlobalTheory.MBLow.Cl.FJ

theorem GlobalTheory.MBLow.Cl.FJD.termwise {J E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : J → E → ℂ} {F : E → ℂ}
    (hf : ∀ i, Differentiable ℂ (f i)) (hF : Differentiable ℂ F) (hs : ∀ Z, ∑' i, f i Z = F Z) (Z W : E)
    {u : J → ℝ} (hu : Summable u) (hb : ∀ i (s : ℂ), ‖s‖ ≤ 2 → ‖f i (Z + s • W)‖ ≤ u i) :
    (Summable fun i => ‖fderiv ℂ (f i) Z W‖) ∧ ∑' i, fderiv ℂ (f i) Z W = fderiv ℂ F Z W := by sorry
