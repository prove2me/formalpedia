-- Prove2me | Theorems.hex_26.hex_46.Thm_GlobalTheory_Dict_ThetaHalf_EF_inv_smul
-- name    : GlobalTheory.Dict.ThetaHalf.EF_inv_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:07.660836+00:00
-- url     : https://prove2.me/theorems/26462615-9f90-5043-b7e9-b1d69db96e27
-- title:
--   Theta Half: EF inv smul
-- statement:
--   The Theta Half construction uses the EF inv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOneThetaNeZeroOnIdealHalfLattice.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOneThetaNeZeroOnIdealHalfLattice.lean#L17-L22

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionNeZeroAtDivisionPointSelfDualStatement
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOneThetaNeZeroOnIdealHalfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open GlobalTheory.SW hiding Level
open scoped ComplexConjugate Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThetaHalf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.Dict.ThetaHalf.EF_inv_smul (X : Data E r) (M : ℕ) (u v : Fin r → E) :
    EF X ((M : E)⁻¹ • u) v = (M : ℚ)⁻¹ * EF X u v := by sorry
