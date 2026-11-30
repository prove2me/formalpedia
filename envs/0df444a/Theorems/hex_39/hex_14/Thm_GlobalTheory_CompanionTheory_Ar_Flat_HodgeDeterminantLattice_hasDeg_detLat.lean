-- Prove2me | Theorems.hex_39.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_hasDeg_detLat
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.hasDeg_detLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:28:08.417727+00:00
-- url     : https://prove2.me/theorems/39147047-81e7-486b-b809-214787084092
-- title:
--   Hodge Determinant Lattice: has Deg det Lat
-- statement:
--   The Hodge Determinant Lattice construction uses the has Deg det Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L142-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L142-L148

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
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
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.hasDeg_detLat {L : Lat ξ F} {u u' : Fin r → F} (hu : LinearIndependent Ω u) (hu' : LinearIndependent Ω u')
    (hsp : ∀ i, u' i ∈ Submodule.span Ω (Set.range u)) {ϖ : Ω} {Γ : FibreCurve ξ ϖ} {d : ℤ}
    (h : Γ.HasDeg (detLat L u') d) : Γ.HasDeg (detLat L u) d := by sorry
