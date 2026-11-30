-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.exists_basis_eigSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:11.780432+00:00
-- url     : https://prove2.me/submissions/1b35866c-67b1-4041-a27c-cf55e72fb8f0

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_14.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_linearIndependent_eigProj
import Theorems.hex_e7.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_span_eigProj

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
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
theorem _root_.solution : ∃ u : Fin r → V × Module.Dual Ω V, LinearIndependent Ω u ∧
    Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ := by
  obtain ⟨U, hU, x, h⟩ := 𝓗.free ⟨genPt ξ, specializes_rfl⟩
  exact ⟨_, linearIndependent_eigProj σ (h _ hU), span_eigProj σ (h _ hU)⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
