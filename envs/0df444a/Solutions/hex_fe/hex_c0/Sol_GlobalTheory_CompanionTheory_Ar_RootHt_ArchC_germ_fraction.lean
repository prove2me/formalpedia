-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.germ_fraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:52:50.067277+00:00
-- url     : https://prove2.me/submissions/96cf252c-85d8-4c0e-b96f-99bf6ba28f5f

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {p : X} (hp : p ∈ U)
    (s : X.presheaf.stalk p) : ∃ t₁ t₂ : Γ(X, U), IsUnit (X.presheaf.germ U p hp t₂) ∧
      s * X.presheaf.germ U p hp t₂ = X.presheaf.germ U p hp t₁ := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨p, hp⟩ : U)
  haveI := hU.isLocalization_stalk (⟨p, hp⟩ : U)
  obtain ⟨⟨t₁, t₂⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf (⟨p, hp⟩ : U)).asIdeal.primeCompl s
  exact ⟨t₁, t₂, IsLocalization.map_units _ t₂, h⟩
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
