-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.galTransport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:02.456302+00:00
-- url     : https://prove2.me/submissions/de18bb83-431e-42e9-8a00-7285ea2498c1

import Mathlib
import Definitions.hex_2a.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelInertiaLeLevelDec
import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_2c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GalTransport
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_53.hex_a7.Thm_KStar_TotallyRealRoots_cyclotomicCharacter_conj
import Theorems.hex_2f.hex_31.Thm_ReciprocityTheory_Gal_isOpen_setOf_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (F' Ω' : Type) [Field F'] [NumberField F'] [Field Ω'] [Algebra F' Ω'] [IsAlgClosure F' Ω'] (f : F →+* F') (σ : Ω ≃+* Ω'), (∀ x, σ (algebraMap F Ω x) = algebraMap F' Ω' (f x)) →
      ∃ φ : G F' Ω' →* G F Ω, Continuous φ ∧ (∀ g x, σ (φ g x) = g (σ x)) ∧ (∀ (l : ℕ) [Fact l.Prime] (g : G F' Ω'), cycZ F Ω l (φ g) = cycZ F' Ω' l g) ∧ Function.Injective φ ∧ (Function.Surjective f → Function.Surjective φ) := by
  intro F Ω _ _ _ _ _ F' Ω' _ _ _ _ _ f σ hσ
  have hc : ∀ g : G F' Ω', ∀ x : F,
      ((σ.trans g.toRingEquiv).trans σ.symm) (algebraMap F Ω x) = algebraMap F Ω x := by
    intro g x
    simp only [RingEquiv.trans_apply, hσ, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes]
    rw [← hσ, RingEquiv.symm_apply_apply]
  let φ : G F' Ω' →* G F Ω :=
    { toFun := fun g => AlgEquiv.ofRingEquiv (hc g)
      map_one' := by
        ext x
        simp
      map_mul' := by
        intro a b
        ext x
        simp }
  have hφ : ∀ g x, φ g x = σ.symm (g (σ x)) := fun _ _ => rfl
  haveI : Algebra.IsAlgebraic F' Ω' := IsAlgClosure.isAlgebraic
  refine ⟨φ, ?_, fun g x => by rw [hφ, σ.apply_symm_apply], ?_, ?_, ?_⟩
  · apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one, Filter.tendsto_def]
    intro U hU
    obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 hU
    let b := Module.finBasis F E
    have hV : (⋂ i, {g : G F' Ω' | g (σ (b i)) = σ (b i)}) ∈ nhds (1 : G F' Ω') :=
      Filter.iInter_mem.2 fun i =>
        IsOpen.mem_nhds (isOpen_setOf_apply (σ (b i)) (fun y => y = σ (b i))) rfl
    refine Filter.mem_of_superset hV ?_
    intro g hg
    apply hEU
    have hb : ∀ i, φ g (b i) = b i := by
      intro i
      rw [hφ, Set.mem_iInter.1 hg i, RingEquiv.symm_apply_apply]
    show φ g ∈ fixingSubgroup (G F Ω) (E : Set Ω)
    rw [mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def]
    have hs := congrArg (fun z : E => (z : Ω)) (b.sum_repr ⟨y, hy⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hs
    rw [← hs, map_sum]
    simp [map_smul, hb]
  · intro l _ g
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
    haveI : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap F' Ω').injective
    haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
    haveI : IsAlgClosed Ω' := IsAlgClosure.isAlgClosed F'
    simp only [cycZ, MonoidHom.comp_apply]
    refine (KStar.TotallyRealRoots.cyclotomicCharacter_conj σ _ _ fun x => ?_).symm
    show g (σ x) = σ (φ g x)
    rw [hφ, σ.apply_symm_apply]
  · intro a b h
    ext y
    have := congrArg (fun k : G F Ω => k (σ.symm y)) h
    simpa [hφ] using this
  · intro hf h
    have hc' : ∀ y : F', ((σ.symm.trans h.toRingEquiv).trans σ) (algebraMap F' Ω' y) =
        algebraMap F' Ω' y := by
      intro y
      obtain ⟨x, rfl⟩ := hf y
      rw [← hσ]
      simp
    exact ⟨AlgEquiv.ofRingEquiv hc', by ext x; simp [hφ]⟩
end UpperTheory.V.LDataCardLeFinrank
