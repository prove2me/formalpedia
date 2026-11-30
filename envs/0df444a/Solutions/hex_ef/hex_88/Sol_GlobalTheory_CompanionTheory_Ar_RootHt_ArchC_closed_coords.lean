-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.ArchC.closed_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:23:04.363818+00:00
-- url     : https://prove2.me/submissions/2bfd48cf-2629-40c9-8f0a-a24c081ec23e

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_point_of_ringHom
import Theorems.hex_b1.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_genMap_germ
import Theorems.hex_f7.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_val_of_fractions
import Theorems.hex_50.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_ringHom_of_relations
import Theorems.hex_10.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_relation_limit
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchC_coords_of_values
import Theorems.hex_7c.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_ArchB_in_chart
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω)
    (hall : ∀ q : X, genPt ξ ⤳ q)
    (tie : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩))
    (w : (Σ k, J k) → ℂ) (hw : w ∈ closure {w' : (Σ k, J k) → ℂ | ∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w'})
    (hne : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) : ∃ z : Sp ℂ ⟶ X, CoordsAt ξ y z w := by
  choose c hc using hne
  have hξ := tie.gen

  have h2 : ∀ᶠ v : (Σ k, J k) → ℂ in 𝓝 w, ∀ k, v ⟨k, c k⟩ ≠ 0 :=
    eventually_all.2 fun k => (continuous_apply _).continuousAt.eventually_ne (hc k)
  obtain ⟨v, hv, z₀, hz₀⟩ := mem_closure_iff_nhds.1 hw _ h2
  have hch₀ := in_chart (hall (centre z₀)) hz₀ hv
  have hx : (∏ k, y ⟨k, c k⟩) ≠ 0 := hch₀.1
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (Finset.prod_ne_zero_iff.1 hx) k (Finset.mem_univ k)
  obtain ⟨U, hU, hmem⟩ := tie.affine c hx
  have hp₀ : centre z₀ ∈ U := (hmem _).2 ⟨hall _, hch₀⟩
  set r : ((k : K) → J k) → Ω := fun c' => (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩ with hr

  obtain ⟨φ, hφ⟩ := ringHom_of_relations r (fun c' => segreRatio c c' w)
    (fun P hP => relation_limit hall hξ c hw hc P hP)

  let e : Γ(X, U) →+* Ω := (genMap ξ ⟨centre z₀, hall _⟩).comp (X.presheaf.germ U _ hp₀).hom
  have he : ∀ {p : X} (hp : p ∈ U) (t : Γ(X, U)), genMap ξ ⟨p, hall p⟩ (X.presheaf.germ U p hp t) = e t := by
    intro p hp t
    show _ = genMap ξ ⟨centre z₀, hall _⟩ (X.presheaf.germ U _ hp₀ t)
    rw [genMap_germ U (hall p) hp t, genMap_germ U (hall _) hp₀ t]
  have hA : ∀ t, e t ∈ Algebra.adjoin ℤ (Set.range r) := fun t =>
    (tie.ring c hx (e t)).2 fun p hp => ⟨X.presheaf.germ U p.1 ((hmem p.1).2 ⟨p.2, hp⟩) t, he _ t⟩
  let e' : Γ(X, U) →+* Algebra.adjoin ℤ (Set.range r) := e.codRestrict _ hA
  let g : Γ(X, U) →+* ℂ := φ.comp e'
  obtain ⟨hcz, hgerm⟩ := point_of_ringHom hU g
  set z : Sp ℂ ⟶ X := Spec.map (CommRingCat.ofHom g) ≫ hU.fromSpec with hz
  obtain ⟨hgz, hchz⟩ := (hmem _).1 hcz

  have hval : ∀ a (ha : a ∈ Algebra.adjoin ℤ (Set.range r)), ValAt ξ z a (φ ⟨a, ha⟩) := by
    intro a ha
    refine val_of_fractions hU hcz hgz g hgerm ((tie.ring c hx a).1 ha _ hchz) fun t₁ t₂ h => ?_
    rw [he hcz, he hcz] at h
    have : (⟨a, ha⟩ : Algebra.adjoin ℤ (Set.range r)) * e' t₂ = e' t₁ := Subtype.ext h
    have := congrArg φ this
    rwa [map_mul] at this
  refine ⟨z, coords_of_values hξ c hc hy fun c' => ?_⟩
  have hj : r c' ∈ Algebra.adjoin ℤ (Set.range r) := Algebra.subset_adjoin ⟨c', rfl⟩
  have := hval _ hj
  rwa [hφ c' hj] at this
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
