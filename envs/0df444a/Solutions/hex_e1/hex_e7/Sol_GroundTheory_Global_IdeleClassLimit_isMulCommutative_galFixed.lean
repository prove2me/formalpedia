-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.isMulCommutative_galFixed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:09.124776+00:00
-- url     : https://prove2.me/submissions/f9e465f8-ff36-4790-8025-41d7b3d4a4ed

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_ed.hex_52.Thm_GroundTheory_Global_IdeleClassLimit_apply_eq_or_eq_neg
import Theorems.hex_98.hex_bb.Thm_GroundTheory_Global_IdeleClassLimit_galFixed_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
theorem solution : IsMulCommutative (E.1 ≃ₐ[(fixedSubfield τ).1] E.1) := by
  exact ⟨⟨fun σ ρ ↦ galFixed_ext hτ hi hτi (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    rcases apply_eq_or_eq_neg hτ hi hτi σ with h1 | h1 <;>
      rcases apply_eq_or_eq_neg hτ hi hτi ρ with h2 | h2 <;>
      simp only [h1, h2, map_neg, neg_neg])⟩⟩
