-- Prove2me | solution 1 for EquivariantHomogeneous.double_coset_kernel_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:11:31.571129+00:00
-- url     : https://prove2.me/submissions/2c515b61-cc9d-4a19-953f-ba86dbbb19af

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (s₁ : CosetSection H₁) (γ : DoubleCosetSection H₂ H₁)
    (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂) :
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, restrictKernel γ κ ∈ kernelsD s₁ γ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsD s₁ γ ρ₁ ρ₂, extendKernel s₁ γ ρ₁ ρ₂ κ ∈ kernelsC s₁ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, extendKernel s₁ γ ρ₁ ρ₂ (restrictKernel γ κ) = κ) ∧
    (∀ κ ∈ kernelsD s₁ γ ρ₁ ρ₂, restrictKernel γ (extendKernel s₁ γ ρ₁ ρ₂ κ) = κ) := by
  classical
  let p (x : DoubleCoset.Quotient (H₂ : Set G) (H₁ : Set G)) : G ⧸ H₁ := QuotientGroup.mk (γ.toFun x)
  let d := dcOf H₂ H₁
  have dm (g : G) : d (QuotientGroup.mk g) = DoubleCoset.mk H₂ H₁ g := by
    let y : G ⧸ H₁ := QuotientGroup.mk g
    have out : (QuotientGroup.mk y.out : G ⧸ H₁) = QuotientGroup.mk g := Quotient.out_eq y
    have mem := QuotientGroup.eq.mp out
    exact (DoubleCoset.eq H₂ H₁ _ _).mpr ⟨1,H₂.one_mem,_,mem,by simp [y]⟩
  have dp (x) : d (p x) = x := (dm _).trans (γ.mk_toFun x)
  have di (h : H₂) (y : G ⧸ H₁) : d ((h:G) • y) = d y := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    change d (QuotientGroup.mk ((h:G)*g)) = _
    rw [dm,dm]
    exact ((DoubleCoset.eq H₂ H₁ _ _).mpr ⟨h,h.property,1,H₁.one_mem,by simp⟩).symm
  let sel (y : G ⧸ H₁) := Classical.epsilon fun h : H₂ => y = (h:G) • p (d y)
  have hs (y : G ⧸ H₁) : y = (sel y : G) • p (d y) := by
    refine Classical.epsilon_spec (p := fun h : H₂ => y = (h:G) • p (d y)) ?_
    obtain ⟨h,hh,k,hk,eq⟩ := (DoubleCoset.eq H₂ H₁ _ _).mp (γ.mk_toFun (d y) :
      DoubleCoset.mk H₂ H₁ (γ.toFun (d y)) = DoubleCoset.mk H₂ H₁ y.out)
    refine ⟨⟨h,hh⟩,?_⟩
    calc
      y = QuotientGroup.mk y.out := (Quotient.out_eq y).symm
      _ = QuotientGroup.mk (h * γ.toFun (d y)) := by rw [eq,QuotientGroup.mk_mul_of_mem _ hk]
      _ = _ := rfl
  let T (h : H₂) (y : G ⧸ H₁) (A : V₁ →ₗ[ℝ] V₂) := (ρ₂ h).comp (A.comp (ρ₁ (hfun s₁ y h)⁻¹))
  have coc (h k : H₂) (y : G ⧸ H₁) : hfun s₁ y ((h:G)*k) =
      hfun s₁ ((k:G) • y) h * hfun s₁ y k := by
    apply Subtype.ext
    simp [hfun,mul_smul,mul_assoc]
  have compT (h k : H₂) y A : T (h*k) y A = T h ((k:G) • y) (T k y A) := by
    ext v
    simp [T,coc,Module.End.mul_apply]
  have same (κ) (K : κ ∈ kernelsD s₁ γ ρ₁ ρ₂) (x) (h k : H₂)
      (eq : (h:G) • p x = (k:G) • p x) : T h (p x) (κ x) = T k (p x) (κ x) := by
    let l := k⁻¹*h
    have fix : (l:G) • p x = p x := by simp [l,mul_smul,eq]
    have m : κ x = T l (p x) (κ x) := K x l fix
    calc
      T h (p x) (κ x) = T (k*l) (p x) (κ x) := by simp [l]
      _ = _ := by rw [compT,fix,← m]
  have ex (κ) (y) : extendKernel s₁ γ ρ₁ ρ₂ κ y = T (sel y) (p (d y)) (κ (d y)) := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro κ K x h fix
    simpa only [restrictKernel,fix] using K h (QuotientGroup.mk (γ.toFun x))
  · intro κ K h y
    let z := (h:G) • y
    have dz : d z = d y := di h y
    have hz : (sel z : G) • p (d y) = ((h*sel y : H₂):G) • p (d y) := by
      rw [← dz,← hs z,dz]
      change (h:G) • y = ((h:G)*(sel y:G)) • p (d y)
      rw [mul_smul,← hs y]
    change extendKernel _ _ _ _ κ z = T h y (extendKernel _ _ _ _ κ y)
    rw [ex,ex,dz,same κ K _ _ _ hz,compT,← hs y]
  · intro κ K
    funext y
    rw [ex]
    exact (K (sel y) (p (d y))).symm.trans (congrArg κ (hs y).symm)
  · intro κ K
    funext x
    change extendKernel _ _ _ _ κ (p x) = κ x
    rw [ex,dp]
    have fix := (hs (p x)).symm
    rw [dp] at fix
    exact (K x _ fix).symm

end EquivariantHomogeneous
