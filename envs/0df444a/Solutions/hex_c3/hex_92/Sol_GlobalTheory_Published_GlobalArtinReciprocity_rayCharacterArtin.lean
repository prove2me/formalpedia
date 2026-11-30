-- Prove2me | solution 1 for GlobalTheory.Published.GlobalArtinReciprocity.rayCharacterArtin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:42.999136+00:00
-- url     : https://prove2.me/submissions/c3b69b23-b7a7-4ab2-b52f-4602c6c43106

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Theorems.hex_c4.hex_ed.Thm_GlobalTheory_RayChar_isOpen_congrIdl
import Theorems.hex_7a.hex_2d.Thm_GlobalTheory_RayChar_exists_idelic
import Theorems.hex_6d.hex_88.Thm_GlobalTheory_RayChar_map_unit
import Theorems.hex_43.hex_6a.Thm_GlobalTheory_RayChar_local_mem_unitIdl
import Theorems.hex_bb.hex_a5.Thm_GlobalTheory_RayChar_local_mem_congrIdl
import Theorems.hex_9e.hex_aa.Thm_GlobalTheory_RayChar_map_unif
import Theorems.hex_59.hex_37.Thm_GlobalTheory_RayChar_map_local_unit
import Theorems.hex_ad.hex_a2.Thm_GlobalTheory_RayChar_exists_integer_near
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_FrobDense_eq_one_of_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ad.hex_ee.Thm_GlobalTheory_Mem_UnitOpen_isOpen_unitIdl
import Theorems.hex_6c.hex_07.Thm_Neutral_B1_valued_algebraMap_eq_one
import Theorems.hex_c6.hex_ac.Thm_P2M_GlobalTheory_HeckeGal_continuous_of_isOpen_ker__a1c5cff15c2b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Published
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.Mem.Chr GlobalTheory.RayChar
namespace GlobalTheory.Published
namespace GlobalArtinReciprocity
theorem _root_.solution (H : GlobalArtinReciprocity) : RayCharacterArtin := by
  intro F Ω _ _ _ _ _ 𝔪 hm A _ f hf
  obtain ⟨art, ha⟩ := H F Ω
  obtain ⟨ψ, h1, h2⟩ := exists_idelic hm f hf
  have hopen : IsOpen (ψ.ker : Set (Ideles F)) :=
    Subgroup.isOpen_mono (H₁ := unitIdl F ⊓ congrIdl 𝔪) (fun a h => map_unit h1 h.1 h.2)
      (GlobalTheory.Mem.UnitOpen.isOpen_unitIdl.inter (isOpen_congrIdl hm))
  have hker : art.ker ≤ ψ.ker := by
    rw [ha.ker]
    refine Subgroup.topologicalClosure_minimal _ (sup_le h2 ?_) (ψ.ker.isClosed_of_isOpen hopen)
    rintro _ ⟨y, -, rfl⟩
    exact map_unit h1 (fun v => map_one (Valued.v : Valuation (v.adicCompletion F) _))
      fun v hv => (congrIdl 𝔪).one_mem v hv
  let χ : Gab F Ω →* A := art.liftOfSurjective ha.quot.surjective ⟨ψ, hker⟩
  have hχ : ∀ a, χ (art a) = ψ a := fun a =>
    art.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ha.quot.surjective) _ a
  let φ : G F Ω →* A := (χ.comp (toAb F Ω))⁻¹
  have hφ : ∀ σ a, art a = toAb F Ω σ → φ σ = (ψ a)⁻¹ := fun σ a e => by
    rw [← hχ, e]; rfl
  have hφo : IsOpen (φ.ker : Set (G F Ω)) := by
    refine Subgroup.isOpen_mono (H₁ := (ψ.ker.map art).comap (toAb F Ω)) ?_
      ((ha.quot.isOpenMap _ hopen).preimage QuotientGroup.continuous_mk)
    rintro σ ⟨a, h, e⟩
    rw [MonoidHom.mem_ker, hφ σ a e, MonoidHom.mem_ker.1 h, inv_one]
  have hfr : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ 𝔪) (B : ValuationSubring Ω), IsPlaceOver B v →
      ∀ σ : G F Ω, IsFrob B (normV v) σ → φ σ = f (primeElt 𝔪 v hv) := fun v hv B hB σ hσ => by
    obtain ⟨u, hu, e⟩ := (ha.frob v B hB _).2 ⟨σ, hσ, rfl⟩
    have := hφ _ _ e
    rwa [map_inv, inv_inj, map_unif h1 hv hu] at this
  refine ⟨φ, hφo, fun v hv B hB σ hσ => ?_, hfr, fun v n 𝔫 hd hv B hB a => ⟨?_, ?_⟩, fun φ' ho' hfr' => ?_⟩
  · obtain ⟨u, hu, e⟩ := (ha.ine v B hB _).2 ⟨σ, hσ, rfl⟩
    rw [hφ _ _ e, map_unit h1 (local_mem_unitIdl hu) (local_mem_congrIdl hv u), inv_one]
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨u, hu, e⟩ := (ha.ine v B hB _).2 ⟨σ, hσ, rfl⟩
    obtain ⟨x, hx1, hx2, hx3⟩ := exists_integer_near hm hd hv hu
    have h0 : (x : F) ≠ 0 := fun h => hx1 (by rw [show x = 0 by exact_mod_cast h]; exact zero_mem _)
    obtain ⟨J, hJ, e'⟩ := map_local_unit hm h1 h2 hd hu h0 hx2 hx3
    exact ⟨x, J, hx1, hx2, hJ, by rw [e', hφ _ _ e]⟩
  · rintro ⟨x, J, hx1, hx2, hJ, rfl⟩
    have h0 := ne_zero_of_eq_span hJ
    have hu : IsUnitAt v (atFin v (Units.mk0 (x : F) h0)) := valued_algebraMap_eq_one F v x hx1
    obtain ⟨J', hJ', e'⟩ := map_local_unit hm h1 h2 hd hu h0 hx2 (by
      rw [show at' v x - ((atFin v (Units.mk0 (x : F) h0) : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 0 from
        sub_self _, map_zero]
      exact zero_le)
    obtain ⟨σ, hσ, e⟩ := (ha.ine v B hB _).1 ⟨_, hu, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    rw [hφ _ _ e.symm, ← e', show J' = J from Subtype.ext (Units.ext (hJ'.trans hJ.symm))]
  · let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    have h := GlobalTheory.FrobDense.eq_one_of_frob F Ω art ha A (φ' * φ⁻¹)
      ((continuous_of_isOpen_ker' φ' ho').mul (continuous_of_isOpen_ker' φ hφo).inv)
      (Ideal.finite_factors hm).toFinset fun v hv B hB σ hσ => by
        have hv' : ¬ v.asIdeal ∣ 𝔪 := fun h => hv ((Set.Finite.mem_toFinset _).2 h)
        rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hfr' v hv' B hB σ hσ, hfr v hv' B hB σ hσ, mul_inv_cancel]
    exact mul_inv_eq_one.1 h
end GlobalArtinReciprocity
end GlobalTheory.Published
