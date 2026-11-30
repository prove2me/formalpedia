-- Prove2me | Theorems.hex_34.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_wedge_eq
-- name    : GlobalTheory.CompanionTheory.Ar.LatModel.wedge_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:49:00.00531+00:00
-- url     : https://prove2.me/theorems/347ee7ea-bf9f-56c9-a310-da33e1936ac9
-- title:
--   Lat Model: wedge eq
-- statement:
--   The Lat Model construction uses the wedge eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L159-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L159-L179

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

theorem GlobalTheory.CompanionTheory.Ar.LatModel.wedge_eq {L : Lat ξ E} {n : ℕ} {b : Fin n → E} {p : Cpt ξ} (h : L.IsFrameAt b p) (k : ℕ) :
    L.wedge k p = Submodule.span (regAt ξ p)
      (Set.range fun σ : Fin k → Fin n => exteriorPower.ιMulti Ω k (b ∘ σ)) := by sorry
