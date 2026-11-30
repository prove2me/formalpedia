-- Prove2me | Theorems.hex_13.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_exists_dualFrame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_dualFrame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:22:41.962616+00:00
-- url     : https://prove2.me/theorems/130b4201-3c9f-5c9f-a01c-18f3aa3c2176
-- title:
--   Frames: exists dual Frame
-- statement:
--   The Frames construction uses the exists dual Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeEigenDecompositionLocal.lean#L150-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeEigenDecompositionLocal.lean#L150-L179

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
variable {E : Type} [Field E] [NumberField E] {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs]
  {ρ : 𝓞 E →+* Module.End Ω Vs} {ρH : 𝓞 E →+* Module.End Ω (Vs × Module.Dual Ω Vs)}

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_dualFrame {q : ℕ} {b : Fin q → Vs} (hb : LinearIndependent Ω b) {τ : E →+* Ω}
    (hspan : Submodule.span Ω (Set.range b) = HT.eigSp ρ τ) :
    ∃ f : Fin q → Module.Dual Ω Vs, (∀ x, HT.eigProj ρ τ x = ∑ j, f j x • b j) ∧
      (∀ j j', f j (b j') = if j = j' then 1 else 0) ∧ (∀ j, f j ∘ₗ HT.eigProj ρ τ = f j) ∧
      ∀ j (c : 𝓞 E), f j ∘ₗ ρ c = τ (c : E) • f j := by sorry
