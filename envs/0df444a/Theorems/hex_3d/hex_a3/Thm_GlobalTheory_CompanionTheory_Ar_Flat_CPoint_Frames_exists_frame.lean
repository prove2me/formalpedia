-- Prove2me | Theorems.hex_3d.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_exists_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:21.372524+00:00
-- url     : https://prove2.me/theorems/3da33d53-75bb-4b7e-bc26-d917f9b9ccd1
-- title:
--   Frames: exists frame
-- statement:
--   The Frames construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeEigenDecompositionLocal.lean#L35-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeEigenDecompositionLocal.lean#L35-L120

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Subring K) [IsLocalRing A]

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_frame {g p : ℕ} (ℓ : Fin g → V) (hℓ : LinearIndependent K ℓ)
    (hsp : Submodule.span K (Set.range ℓ) = ⊤) (e : Module.End K V) (W : Submodule K V) (he : ∀ x, e x ∈ W)
    (heW : ∀ x ∈ W, e x = x) (hL : ∀ x ∈ Submodule.span A (Set.range ℓ), e x ∈ Submodule.span A (Set.range ℓ))
    (hp : Module.finrank K W = p) :
    ∃ b : Fin p → V, LinearIndependent K b ∧
      Submodule.span A (Set.range b) = Submodule.span A (Set.range ℓ) ⊓ W.restrictScalars A := by sorry
