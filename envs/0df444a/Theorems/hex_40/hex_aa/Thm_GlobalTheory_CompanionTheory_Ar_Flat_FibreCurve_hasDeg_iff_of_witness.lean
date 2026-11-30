-- Prove2me | Theorems.hex_40.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_hasDeg_iff_of_witness
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.hasDeg_iff_of_witness
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:16:53.885834+00:00
-- url     : https://prove2.me/theorems/40aa9a19-e27c-4df1-81ad-ca12be625e5d
-- title:
--   Fibre Curve: has Deg iff of witness
-- statement:
--   The Fibre Curve construction uses the has Deg iff of witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L139-L144

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
attribute [instance] FibreCurve.fk FibreCurve.fκ FibreCurve.alg
open GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
open ProjectiveLinePlaces
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ϖ : Ω} (Γ : FibreCurve ξ ϖ) {L L' M : Lat ξ Ω} {d d' : ℤ}
variable {Γ}
variable (Γ)

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.hasDeg_iff_of_witness (hξ : IsCptGen ξ) (e : Ω) (f : Γ.C.I → Ω) (r : Γ.C.I → Γ.κ)
    (he : L.IsGenAt ⟨centre Γ.η, Γ.η_spec⟩ e)
    (hf : ∀ i, ∃ h : genPt ξ ⤳ centre (Γ.z i), L.IsGenAt ⟨centre (Γ.z i), h⟩ (f i))
    (hr : ∀ i, ValAt ξ Γ.η (e / f i) (r i)) (h0 : ∀ i, r i ≠ 0) (hfin : {i | Γ.C.v i (r i) ≠ 1}.Finite) (d : ℤ) :
    Γ.HasDeg L d ↔ ∑ᶠ i, (Γ.C.w i : ℤ) * (-WithZero.log (Γ.C.v i (r i))) = d := by sorry
