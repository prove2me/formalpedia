-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.vmap_mem_eigW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:59:01.235175+00:00
-- url     : https://prove2.me/submissions/a801f767-6490-4cd7-b190-9d2bc6546798

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Theorems.hex_7e.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_add
import Theorems.hex_6b.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_sub
import Theorems.hex_8f.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_zero
import Theorems.hex_a6.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_smul
import Theorems.hex_86.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_vmap_rhoH
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {f : R →+* S} {B : Germ.FB R d (𝓞 E)}
    {B₂ : Germ.FB S d (𝓞 E)} (h : IsMapOf f B B₂) (τ : 𝓞 E →+* R) {y : (Fin d → R) × (Fin d → R)}
    (hy : y ∈ eigW B τ) : vmap f y ∈ eigW B₂ (f.comp τ) := by
  refine Submodule.iSup_induction (motive := fun y => vmap f y ∈ eigW B₂ (f.comp τ)) _ hy ?_ ?_ ?_
  · rintro a _ ⟨w, rfl⟩
    refine Submodule.mem_iSup_of_mem a ⟨vmap f w, ?_⟩
    simp [vmap_sub, vmap_smul, vmap_rhoH h]
  · simp [vmap_zero]
  · intro y y' h1 h2
    rw [vmap_add]
    exact add_mem h1 h2
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ
