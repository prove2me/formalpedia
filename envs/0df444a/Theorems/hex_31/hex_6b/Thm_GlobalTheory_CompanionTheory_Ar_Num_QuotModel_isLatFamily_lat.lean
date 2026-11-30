-- Prove2me | Theorems.hex_31.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_isLatFamily_lat
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_lat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:46:37.038891+00:00
-- url     : https://prove2.me/theorems/316b0f3d-96a4-5ea6-a29c-e1b78e8a2a43
-- title:
--   Quot Model: is Lat Family lat
-- statement:
--   The Quot Model construction uses the is Lat Family lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L21-L23

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_lat {x : (Σ k, ι k) → Ω} {N : ℕ} (E : ChartBundle o (mseg x) N V) :
    IsLatFamily o x E.lat := by sorry
