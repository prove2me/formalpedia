-- Prove2me | Theorems.hex_33.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalExists_exists_basis
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:39.736313+00:00
-- url     : https://prove2.me/theorems/3321df22-a131-50c1-982b-fa62e2c7f490
-- title:
--   Eval Exists: exists basis
-- statement:
--   The Eval Exists construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L205-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeLatticeExtendScalars.lean#L205-L242

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
variable {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs] {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.exists_basis (ℓ : Fin g → Vs) (hli : LinearIndependent Ω ℓ) (hsp : Submodule.span Ω (Set.range ℓ) = ⊤)
    (R : Subring Ω) (HL : Submodule R (Vs × Module.Dual Ω Vs))
    (hfst : HL.map ((LinearMap.fst Ω Vs (Module.Dual Ω Vs)).restrictScalars R) = Submodule.span R (Set.range ℓ)) :
    ∃ (b : Module.Basis (Fin g) Ω Vs) (B : Module.Basis (Fin g ⊕ Fin g) Ω (Vs × Module.Dual Ω Vs)),
      (⇑b = ℓ) ∧ (∀ i, B (Sum.inl i) ∈ HL ∧ (B (Sum.inl i)).1 = ℓ i) ∧
      (∀ i, B (Sum.inr i) = (0, b.coord i)) ∧
      (∀ h i, B.repr h (Sum.inl i) = b.repr h.1 i) ∧
      (∀ f i, B.repr ((0 : Vs), f) (Sum.inr i) = f (ℓ i)) := by sorry
