-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.val_of_fractions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:02.26768+00:00
-- url     : https://prove2.me/submissions/12c64425-5aa7-4015-b099-09be896a461d

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_fe.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_germ_fraction
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
variable {F : Type} [Field F] {z : Sp F ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (hz : centre z ∈ U) (hgen : genPt ξ ⤳ centre z)
    (g : Γ(X, U) →+* F) (hg : ∀ t, (Scheme.stalkClosedPointTo z).hom (X.presheaf.germ U _ hz t) = g t)
    {a : Ω} {b : F} (ha : a ∈ regAt ξ ⟨centre z, hgen⟩)
    (hb : ∀ t₁ t₂ : Γ(X, U), a * genMap ξ ⟨centre z, hgen⟩ (X.presheaf.germ U _ hz t₂) =
      genMap ξ ⟨centre z, hgen⟩ (X.presheaf.germ U _ hz t₁) → b * g t₂ = g t₁) : ValAt ξ z a b := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t₁, t₂, hu, hst⟩ := germ_fraction hU hz s
  refine ⟨hgen, s, hs, ?_⟩
  have e2 := congrArg (genMap ξ ⟨centre z, hgen⟩) hst
  rw [map_mul, hs] at e2
  have key : ∀ St : X.presheaf.stalk (centre z) →+* F, (∀ t, St (X.presheaf.germ U _ hz t) = g t) → St s = b := by
    intro St hSt
    have e1 : St s * g t₂ = g t₁ := by
      have := congrArg St hst
      rwa [map_mul, hSt, hSt] at this
    have hne : g t₂ ≠ 0 := by
      have := hu.map St
      rw [hSt] at this
      exact this.ne_zero
    exact mul_right_cancel₀ hne (e1.trans (hb t₁ t₂ e2).symm)
  exact key _ hg
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
