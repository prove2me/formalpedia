-- Prove2me | solution 1 for exists_level_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:16.499732+00:00
-- url     : https://prove2.me/submissions/8b6529f4-6c65-4a0d-8a3b-bf5fb5a46a8d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution (U : F →L[ℂ] F) : ∃ β : ℝ, IsUnit (1 - exp (-(β * I)) • U) := by
  have hfin := Module.End.finite_hasEigenvalue (U : F →ₗ[ℂ] F)
  have hinj : InjOn (fun β : ℝ => exp (β * I)) (Icc 0 1) := by
    intro a ha b hb hab
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    have him := congrArg Complex.im hm
    simp at him
    have hpi := Real.pi_gt_three
    rcases lt_trichotomy m 0 with h | h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr h
      nlinarith [ha.1, hb.2]
    · subst h; simpa using him
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [ha.2, hb.1]
  have hinf := (Set.Icc_infinite (zero_lt_one' ℝ)).image hinj
  obtain ⟨μ, ⟨β, hβ, rfl⟩, hnot⟩ := (hinf.diff hfin).nonempty
  refine ⟨β, ContinuousLinearMap.isUnit_iff_bijective.2 ?_⟩
  have hi : Function.Injective ((1 - exp (-(β * I)) • U : F →L[ℂ] F) : F →ₗ[ℂ] F) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    apply hnot
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_, hx0⟩
    rw [Module.End.mem_eigenspace_iff]
    have : x = exp (-(β * I)) • U x := by
      have := hx; simp at this; exact sub_eq_zero.1 this
    simp only [ContinuousLinearMap.coe_coe]
    calc U x = (exp (β * I) * exp (-(β * I))) • U x := by rw [← Complex.exp_add]; simp
      _ = exp (β * I) • x := by rw [mul_smul, ← this]
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
