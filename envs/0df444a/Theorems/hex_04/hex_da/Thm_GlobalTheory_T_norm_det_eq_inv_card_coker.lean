-- Prove2me | Theorems.hex_04.hex_da.Thm_GlobalTheory_T_norm_det_eq_inv_card_coker
-- name    : GlobalTheory.T.norm_det_eq_inv_card_coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:00:18.219483+00:00
-- url     : https://prove2.me/theorems/04daaeca-b1f5-538d-a0a1-543d0cc9d6e7
-- title:
--   T: norm det eq inv card coker
-- statement:
--   The T construction uses the norm det eq inv card coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetEqInvCardCokerStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetEqInvCardCokerStatement.lean#L10-L11

import Mathlib
import Definitions.hex_13.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetEqInvCardCoker
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_15.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetEqInvCardCokerStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_det_eq_inv_card_coker : ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T] [Module.Finite ℤ_[l] T] (φ : T →ₗ[ℤ_[l]] T) (a : ℕ), Nat.card (T ⧸ LinearMap.range φ) = l ^ a → ‖LinearMap.det φ‖ = (l : ℝ) ^ (-(a : ℤ)) := by sorry
