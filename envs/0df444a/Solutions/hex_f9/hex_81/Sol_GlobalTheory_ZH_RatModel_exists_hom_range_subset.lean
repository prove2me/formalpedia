-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_hom_range_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:30:47.326745+00:00
-- url     : https://prove2.me/submissions/6c244354-541a-4156-adbf-0893dbcfc6cc

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_82.hex_73.Thm_P2M_GlobalTheory_ZH_RatModel_comp_toSpec__eq_valMap_c1607e996bc3
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {U : M.Z.Opens} (hU : IsAffineOpen U) (hUne : (U : Set M.Z).Nonempty)
    {V : M'.Z.Opens} (hVne : (V : Set M'.Z).Nonempty) (h : ∀ x ∈ M.ringOn U, φ x ∈ M'.ringOn V) :
    ∃ (p : Sp Ω' ⟶ V) (g : (V : Scheme.{0}) ⟶ M.Z), p ≫ V.ι = M'.pt ∧ Set.range g ⊆ U ∧
      p ≫ g = spMap φ.toRingHom ≫ M.pt := by
  let χ : M.ringOn U →+* M'.ringOn V :=
    (φ.toRingHom.comp (M.ringOn U).val.toRingHom).codRestrict (M'.ringOn V) fun x => h x x.2
  let ψ : Γ(M.Z, U) →+* Γ(M'.Z, V) :=
    (M'.sectionsEquiv V hVne).symm.toRingHom.comp (χ.comp (M.sectionsEquiv U hUne).toRingHom)
  have hr : Set.range M'.pt ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact (top_le_preimage_iff _ _).1 (M'.top_le_preimage_pt hVne)
  have hp := IsOpenImmersion.lift_fac V.ι M'.pt hr
  set p := IsOpenImmersion.lift V.ι M'.pt hr
  have hp' : p ≫ V.toSpecΓ = Spec.map (valMap M'.pt V (M'.top_le_preimage_pt hVne)) := by
    have := comp_toSpecΓ_eq_valMap V p (hp ▸ M'.top_le_preimage_pt hVne)
    simpa only [hp] using this
  refine ⟨p, V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec, hp, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    rw [← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  rw [← Category.assoc, hp']
  conv_rhs => rw [← specMap_valMap_fromSpec hU M.pt (M.top_le_preimage_pt hUne)]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext a
  have e : (M'.sectionsEquiv V hVne (ψ a) : Ω') = φ (M.sectionsEquiv U hUne a) :=
    congrArg Subtype.val ((M'.sectionsEquiv V hVne).apply_symm_apply _)
  exact e
end GlobalTheory.ZH.RatModel
