-- Prove2me | Theorems.hex_38.hex_d8.Thm_GlobalTheory_ZetaB_vecMul_gR
-- name    : GlobalTheory.ZetaB.vecMul_gR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:44.268118+00:00
-- url     : https://prove2.me/theorems/38d8e11e-2f33-5e67-84f7-a66e59035c48
-- title:
--   Zeta B: vec Mul g R
-- statement:
--   The Zeta B construction uses the vec Mul g R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsScalarTowerMdlOm.lean#L204-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsScalarTowerMdlOm.lean#L204-L207

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsScalarTowerMdlOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix
open GlobalTheory GlobalTheory.ZetaB
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
attribute [local instance] isScalarTower_mdl_om

theorem GlobalTheory.ZetaB.vecMul_gR (l N : ℕ) [Fact l.Prime] (hN : (N : ZMod l) ≠ 0) (r₀ : ZMod l) :
    ![-r₀, -1] ᵥ* (((gR l N r₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod l)) = ![0, -1] := by sorry
