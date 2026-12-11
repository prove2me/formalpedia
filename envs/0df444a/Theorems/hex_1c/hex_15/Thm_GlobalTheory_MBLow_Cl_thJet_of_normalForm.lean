-- Prove2me | Theorems.hex_1c.hex_15.Thm_GlobalTheory_MBLow_Cl_thJet_of_normalForm
-- name    : GlobalTheory.MBLow.Cl.thJet_of_normalForm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:16:50.676679+00:00
-- url     : https://prove2.me/theorems/1c156efb-58e0-51e3-a78f-31a3568f734c
-- title:
--   Cl: th Jet of normal Form
-- statement:
--   The Cl construction uses the th Jet of normal Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThJetOfNormalForm.lean#L36-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThJetOfNormalForm.lean#L36-L71

import Mathlib
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharEntireNeZeroAutomorphy
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionInverseImageBaseProductFunctionStatement
import Definitions.hex_a1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedMultiplicationPullbackFunctionStatement
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymLiftTorsionPointClassicalActionStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueTangentLiftEqFirstJetStatement
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThJetOfNormalForm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl

theorem GlobalTheory.MBLow.Cl.thJet_of_normalForm : ∀ (g : ℕ) (x : KeyIn ℂ) (hg : x.P.g = g) (u : HolUnif x.P.A x.P.L g) (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) (c : ℂ) (W : Fin g → Fin g → ℂ), NF x hg u τ a b c W → ∀ m : ℕ, Odd m → ∀ (I : Type) (M N : I → Fin g → ℤ) (pt : I → ((baseOver (Sp ℂ)) ⟶ x.P.A)), (∀ i, (pt i).left = (u.ex (((m : ℂ) ^ 2)⁻¹ • perV τ (M i) (N i))).left) → ∀ e : Fin g → ℂ, ThJet x hg m pt (fun i => c * trF τ a b m (M i) (N i) 0) (fun i j => c * fderiv ℂ (trF τ a b m (M i) (N i)) 0 (W j) + e j * (c * trF τ a b m (M i) (N i) 0)) := by sorry
