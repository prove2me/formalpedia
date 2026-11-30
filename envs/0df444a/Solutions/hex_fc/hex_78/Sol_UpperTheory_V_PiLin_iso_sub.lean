-- Prove2me | solution 1 for UpperTheory.V.PiLin.iso_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:37:03.474587+00:00
-- url     : https://prove2.me/submissions/aa201e44-5eb5-4d2c-851c-b87f6019caa6

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective
import Theorems.hex_22.hex_a3.Thm_UpperTheory_V_PiLin_mem_isotypic_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin
namespace UpperTheory.V.PiLin
theorem _root_.solution {H S Y V : Type} [Group H] [AddCommGroup S] [Module ℂ S] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ H S) (π : Representation ℂ H Y) (ρ : Representation ℂ H V)
    (hσ : σ.IsIrreducible) (j : Y →ₗ[ℂ] V) (hj : Function.Injective j) (he : ∀ g y, j (π g y) = ρ g (j y))
    (h : ∀ y, j y ∈ ⨆ f : {f : S →ₗ[ℂ] V // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1) (y : Y) :
    y ∈ ⨆ f : {f : S →ₗ[ℂ] Y // ∀ g v, f (σ g v) = π g (f v)}, LinearMap.range f.1 := by
  classical
  haveI : σ.IsIrreducible := hσ
  let J : Representation.IntertwiningMap π ρ := j.intertwiningMap_of_isIntertwiningMap π ρ he
  let j' := Representation.IntertwiningMap.equivLinearMapAsModule π ρ J
  have hj' : Function.Injective j' := hj
  have h' : ∀ z, j' z ∈ isotypicComponent (MonoidAlgebra ℂ H) ρ.asModule σ.asModule := by
    intro z
    have hz := h z
    refine Submodule.iSup_induction _ (motive := fun x => ρ.asModuleEquiv.symm x ∈
      isotypicComponent (MonoidAlgebra ℂ H) ρ.asModule σ.asModule) hz ?_ ?_ ?_
    · rintro f x ⟨v, rfl⟩
      let F := Representation.IntertwiningMap.equivLinearMapAsModule σ ρ
        (f.1.intertwiningMap_of_isIntertwiningMap σ ρ f.2)
      have hle : LinearMap.range F ≤ isotypicComponent (MonoidAlgebra ℂ H) ρ.asModule σ.asModule := by
        rcases F.injective_or_eq_zero with hF | hF
        · exact le_sSup ⟨(LinearEquiv.ofInjective F hF).symm⟩
        · rw [hF, LinearMap.range_zero]
          exact bot_le
      exact hle ⟨σ.asModuleEquiv.symm v, rfl⟩
    · simp
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have htop := mem_isotypic_of_injective j' hj' h'
  have hy : π.asModuleEquiv.symm y ∈ isotypicComponent (MonoidAlgebra ℂ H) π.asModule σ.asModule := by
    rw [htop]
    exact Submodule.mem_top
  rw [isotypicComponent, sSup_eq_iSup'] at hy
  have key := Submodule.iSup_induction _ (motive := fun x => π.asModuleEquiv x ∈
      ⨆ f : {f : S →ₗ[ℂ] Y // ∀ g v, f (σ g v) = π g (f v)}, LinearMap.range f.1) hy
    (by
      rintro ⟨m, ⟨e⟩⟩ x hx
      let L : σ.asModule →ₗ[MonoidAlgebra ℂ H] π.asModule := m.subtype ∘ₗ e.symm.toLinearMap
      let F := (Representation.IntertwiningMap.equivLinearMapAsModule σ π).symm L
      refine Submodule.mem_iSup_of_mem
        ⟨F.toLinearMap, fun g v => Representation.IntertwiningMap.isIntertwining σ π F g v⟩
        ⟨σ.asModuleEquiv (e ⟨x, hx⟩), ?_⟩
      show (L (e ⟨x, hx⟩) : π.asModule) = x
      simp [L])
    (by simp)
    (by
      intro x z hx hz
      rw [map_add]
      exact Submodule.add_mem _ hx hz)
  simpa using key
end UpperTheory.V.PiLin
