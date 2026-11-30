-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.smul_eq_zero_of_aeval_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:29.448391+00:00
-- url     : https://prove2.me/submissions/f7ebc7d9-04e3-42a0-9b15-b1972f58867c

import Mathlib
import Definitions.hex_95.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulEqZeroOfAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
open Polynomial
private theorem prod_X_sub_C_dvd_of_eval_eq_zero_of_injOn {O : Type*} [CommRing O] [IsDomain O] (c : ℤ → O) :
    ∀ (s : Finset ℤ), Set.InjOn c (↑s : Set ℤ) → ∀ Q : O[X], (∀ k ∈ s, Q.eval (c k) = 0) →
      (∏ k ∈ s, (X - C (c k))) ∣ Q := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ Q _; simp
  | @insert a s ha ih =>
    intro hinj Q hQ
    have hroot : Q.IsRoot (c a) := hQ a (Finset.mem_insert_self a s)
    obtain ⟨Q', hQ'⟩ : (X - C (c a)) ∣ Q := by
      first
        | exact Polynomial.dvd_iff_isRoot.mpr hroot
        | exact ⟨_, (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot).symm⟩
    have hinj' : Set.InjOn c (↑s : Set ℤ) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hQ'0 : ∀ k ∈ s, Q'.eval (c k) = 0 := by
      intro k hk
      have h1 : Q.eval (c k) = 0 := hQ k (Finset.mem_insert_of_mem hk)
      rw [hQ', eval_mul, eval_sub, eval_X, eval_C] at h1
      have hne : c k - c a ≠ 0 := by
        intro h
        have hka : k = a := hinj (by simp [hk]) (by simp) (sub_eq_zero.mp h)
        exact ha (hka ▸ hk)
      exact (mul_eq_zero.mp h1).resolve_left hne
    rw [Finset.prod_insert ha, hQ']
    exact mul_dvd_mul_left _ (ih hinj' Q' hQ'0)
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Polynomial
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] {V : Type*} [AddCommGroup V] [Module O V]
    (T : Module.End O V) (S₁ S₂ : Finset ℤ) (c : ℤ → O) (d : O) (x : V)
    (hdisj : Disjoint S₁ S₂) (hinj : Set.InjOn c (↑(S₁ ∪ S₂) : Set ℤ))
    (h₁ : aeval T (∏ m ∈ S₁, (X - C (c m))) x = 0)
    (h₂ : aeval T (∏ m ∈ S₂, (X - C (c m))) x = 0)
    (hd : ∀ m ∈ S₁, ((∏ m' ∈ S₁.erase m, (c m - c m')) * ∏ m' ∈ S₂, (c m - c m')) ∣ d) :
    d • x = 0 := by
  have hd' : ∀ m ∈ S₁, ∃ e : O,
      d = ((∏ m' ∈ S₁.erase m, (c m - c m')) * ∏ m' ∈ S₂, (c m - c m')) * e :=
    fun m hm => hd m hm
  choose! e he using hd'
  obtain ⟨R, hR⟩ : ∃ R : O[X], R = (∑ m ∈ S₁, C (e m) * ∏ m' ∈ S₁.erase m, (X - C (c m'))) *
      ∏ m' ∈ S₂, (X - C (c m')) := ⟨_, rfl⟩
  have hRx : aeval T R x = 0 := by
    rw [hR, map_mul]
    first
      | (rw [Module.End.mul_apply, h₂, map_zero])
      | (rw [LinearMap.mul_apply, h₂, map_zero])
      | (simp [h₂])
  have hev : ∀ k ∈ S₁, R.eval (c k) = d := by
    intro k hk
    rw [hR, eval_mul, eval_finset_sum, eval_prod]
    rw [Finset.sum_eq_single k]
    · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      rw [he k hk]
      ring
    · intro m _ hmk
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hmk, hk⟩) (sub_self _))
    · intro h
      exact absurd hk h
  have hdvd : (∏ m ∈ S₁, (X - C (c m))) ∣ R - C d := by
    apply prod_X_sub_C_dvd_of_eval_eq_zero_of_injOn c S₁
      (hinj.mono (Finset.coe_subset.mpr (by intro y hy; exact Finset.mem_union_left _ hy)))
    intro k hk
    rw [eval_sub, eval_C, hev k hk, sub_self]
  obtain ⟨F, hF⟩ := hdvd
  have hCd : C d = R - (∏ m ∈ S₁, (X - C (c m))) * F := by
    rw [← hF]
    ring
  have hCx : aeval T (C d) x = d • x := by
    first
      | (rw [aeval_C, Module.algebraMap_end_apply])
      | (simp [Algebra.algebraMap_eq_smul_one])
      | simp
  have hP1F : aeval T ((∏ m ∈ S₁, (X - C (c m))) * F) x = 0 := by
    rw [mul_comm, map_mul]
    first
      | (rw [Module.End.mul_apply, h₁, map_zero])
      | (rw [LinearMap.mul_apply, h₁, map_zero])
      | (simp [h₁])
  rw [← hCx, hCd, map_sub, LinearMap.sub_apply, hRx, hP1F, sub_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries
