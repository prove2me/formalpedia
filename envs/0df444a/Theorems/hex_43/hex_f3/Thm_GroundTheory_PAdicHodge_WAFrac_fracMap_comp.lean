-- Prove2me | Theorems.hex_43.hex_f3.Thm_GroundTheory_PAdicHodge_WAFrac_fracMap_comp
-- name    : GroundTheory.PAdicHodge.WAFrac.fracMap_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:34:38.882617+00:00
-- url     : https://prove2.me/theorems/43f35df3-25f5-5213-a313-ae4c62e54e03
-- title:
--   WAFrac: frac Map comp
-- statement:
--   The WAFrac construction uses the frac Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracGeneric.lean#L31-L37

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ_[p] R]

theorem GroundTheory.PAdicHodge.WAFrac.fracMap_comp (f₁ f₂ : R →+* R) (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂)
    (h : ∀ x, f₁ (f₂ x) = f₂ (f₁ x)) (y : FractionRing R) :
    fracMap f₁ h₁ (fracMap f₂ h₂ y) = fracMap f₂ h₂ (fracMap f₁ h₁ y) := by sorry
