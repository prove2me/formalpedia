-- Prove2me | Theorems.hex_1e.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_isDegOn_zero
-- name    : GlobalTheory.CompanionTheory.Ar.LatModel.isDegOn_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:48:45.288235+00:00
-- url     : https://prove2.me/theorems/1ebd8f75-3a71-4210-9d90-528c086dee79
-- title:
--   Lat Model: is Deg On zero
-- statement:
--   The Lat Model construction uses the is Deg On zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L181-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L181-L183

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.LatModel.isDegOn_zero (L : Lat ξ E) (a : Unit → ℤ) {e₀ : E} (he : e₀ ≠ 0) :
    L.IsDegOn Set.univ (K := Unit) (ι := fun _ => Unit) (fun _ => 0) a e₀ := by sorry
