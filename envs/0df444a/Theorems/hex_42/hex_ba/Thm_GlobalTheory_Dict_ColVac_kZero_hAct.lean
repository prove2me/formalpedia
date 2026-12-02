-- Prove2me | Theorems.hex_42.hex_ba.Thm_GlobalTheory_Dict_ColVac_kZero_hAct
-- name    : GlobalTheory.Dict.ColVac.kZero_hAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:36.319831+00:00
-- url     : https://prove2.me/theorems/42babcaa-29dc-5ad1-b2db-61bc8014929d
-- title:
--   Col Vac: k Zero h Act
-- statement:
--   The Col Vac construction uses the k Zero h Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L153-L159

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.Dict.ColVac.kZero_hAct {h : Matrix (Fin n) (Fin n) E} (hu : ccT h * h = 1) (x₁ x₂ : Frame X.Ψ r)
    (z₁ z₂ : Fin n → Fin g → ℂ) :
    kZero X idx x₁ x₂ (Dict.hAct X idx h z₁) (fun k i => conj (Dict.hAct X idx h z₂ k i)) =
      kZero X idx x₁ x₂ z₁ (fun k i => conj (z₂ k i)) := by sorry
