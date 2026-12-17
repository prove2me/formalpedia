-- Prove2me | Theorems.hex_10.hex_12.Thm_GlobalTheory_T_liftBaseChange_padicInt_injective_saturated_of_modL
-- name    : GlobalTheory.T.liftBaseChange_padicInt_injective_saturated_of_modL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:31:16.552156+00:00
-- url     : https://prove2.me/theorems/10125a7b-38f1-5c4a-9ed8-44845ba70202
-- title:
--   T: lift Base Change padic Int injective saturated of mod L
-- statement:
--   The T construction uses the lift Base Change padic Int injective saturated of mod L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftBaseChangePadicIntInjectiveSaturatedOfModLStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftBaseChangePadicIntInjectiveSaturatedOfModLStatement.lean#L10-L11

import Mathlib
import Definitions.hex_87.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftBaseChangePadicIntInjectiveSaturatedOfModL
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_36.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftBaseChangePadicIntInjectiveSaturatedOfModLStatement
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

theorem GlobalTheory.T.liftBaseChange_padicInt_injective_saturated_of_modL : ∀ (l : ℕ) [Fact l.Prime] (H T : Type) [AddCommGroup H] [Module.Finite ℤ H] [Module.Free ℤ H] [AddCommGroup T] [Module ℤ_[l] T], (∀ t : T, (l : ℤ_[l]) • t = 0 → t = 0) → ∀ φ : H →+ T, (∀ (h : H) (t : T), φ h = (l : ℤ_[l]) • t → ∃ h' : H, h = l • h') → Function.Injective (φ.toIntLinearMap.liftBaseChange ℤ_[l]) ∧ ∀ t : T, (l : ℤ_[l]) • t ∈ LinearMap.range (φ.toIntLinearMap.liftBaseChange ℤ_[l]) → t ∈ LinearMap.range (φ.toIntLinearMap.liftBaseChange ℤ_[l]) := by sorry
