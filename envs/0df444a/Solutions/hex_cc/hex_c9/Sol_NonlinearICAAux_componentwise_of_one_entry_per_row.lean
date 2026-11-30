-- Prove2me | solution 1 for NonlinearICAAux.componentwise_of_one_entry_per_row
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:23:42.969262+00:00
-- url     : https://prove2.me/submissions/7a407549-130c-4d5e-82a0-bf3948ae2693

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n : ℕ} (v : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hv : IsC2Diffeo v)
    (hrow : ∀ (y : Fin n → ℝ) (i j j' : Fin n), j ≠ j' →
      partialDeriv (fun y => v y i) j y * partialDeriv (fun y => v y i) j' y = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∃ ν : Fin n → ℝ → ℝ, (∀ i, Function.Bijective (ν i)) ∧
      ∀ y i, v y i = ν i (y (σ i)) := by
  have hv_diff : Differentiable ℝ v := hv.1.differentiable (by decide)
  have hvsym_diff : Differentiable ℝ v.symm := hv.2.differentiable (by decide)
  have hF_contDiff : ∀ i : Fin n, ContDiff ℝ 2 (fun y => v y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp hv.1
  have hF_diff : ∀ i : Fin n, Differentiable ℝ (fun y => v y i) := fun i =>
    (hF_contDiff i).differentiable (by decide)
  have hcont_pd : ∀ i j : Fin n, Continuous (fun y => partialDeriv (fun y => v y i) j y) := by
    intro i j
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
      ((hF_contDiff i).continuous_fderiv (by decide))
  have hw_sum : ∀ w : Fin n → ℝ, w = ∑ k : Fin n, w k • Pi.single k (1 : ℝ) := by
    intro w
    ext m
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have hfderiv_sum : ∀ (i : Fin n) (y w : Fin n → ℝ),
      fderiv ℝ (fun y => v y i) y w = ∑ k : Fin n, w k * partialDeriv (fun y => v y i) k y := by
    intro i y w
    conv_lhs => rw [hw_sum w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, partialDeriv]
  have hfderiv_proj : ∀ (i : Fin n) (y w : Fin n → ℝ),
      fderiv ℝ (fun y => v y i) y w = fderiv ℝ v y w i := by
    intro i y w
    have h1 : HasFDerivAt (fun y => v y i)
        ((ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ v y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y (hv_diff y).hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hrow_nonempty : ∀ (y : Fin n → ℝ) (i : Fin n),
      ∃ j : Fin n, partialDeriv (fun y => v y i) j y ≠ 0 := by
    intro y i
    by_contra! hall
    have hcomp : HasFDerivAt (fun z => v (v.symm z))
        ((fderiv ℝ v (v.symm (v y))).comp (fderiv ℝ v.symm (v y))) (v y) :=
      (hv_diff (v.symm (v y))).hasFDerivAt.comp (v y) (hvsym_diff (v y)).hasFDerivAt
    have hid : HasFDerivAt (fun z => v (v.symm z))
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (v y) := by
      have heq : (fun z => v (v.symm z)) = id := funext v.apply_symm_apply
      rw [heq]
      exact hasFDerivAt_id (v y)
    have hcomp_id := hcomp.unique hid
    rw [v.symm_apply_apply] at hcomp_id
    let w := fderiv ℝ v.symm (v y) (Pi.single i 1)
    have hw1 : fderiv ℝ v y w i = 1 := by
      have h2 : ((fderiv ℝ v y).comp (fderiv ℝ v.symm (v y))) (Pi.single i 1) =
          ContinuousLinearMap.id ℝ (Fin n → ℝ) (Pi.single i 1) :=
        congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (Pi.single i 1)) hcomp_id
      simpa [w, Pi.single_eq_same] using congr_arg (fun z : Fin n → ℝ => z i) h2
    have hw0 : fderiv ℝ v y w i = 0 := by
      rw [← hfderiv_proj i y w, hfderiv_sum i y w]
      simp [hall]
    exact one_ne_zero (hw1.symm.trans hw0)
  have hcol_const : ∀ i : Fin n, ∃ j : Fin n, ∀ (y : Fin n → ℝ) (k : Fin n),
      k ≠ j → partialDeriv (fun y => v y i) k y = 0 := by
    intro i
    obtain ⟨j, hj0⟩ := hrow_nonempty 0 i
    refine ⟨j, fun y k hkj => ?_⟩
    let U : Set (Fin n → ℝ) := {z | partialDeriv (fun y => v y i) j z ≠ 0}
    let V : Set (Fin n → ℝ) := {z | ∃ m : Fin n, m ≠ j ∧ partialDeriv (fun y => v y i) m z ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage (hcont_pd i j)
    have hV_open : IsOpen V := by
      have hV_eq : V = ⋃ m : Fin n, ⋃ (_ : m ≠ j), {z | partialDeriv (fun y => v y i) m z ≠ 0} := by
        ext z
        simp [V]
      rw [hV_eq]
      exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_ne.preimage (hcont_pd i m)
    have hUV_sub : (Set.univ : Set (Fin n → ℝ)) ⊆ U ∪ V := by
      intro z _
      obtain ⟨m, hm⟩ := hrow_nonempty z i
      by_cases hmj : m = j
      · left
        simpa [U, hmj] using hm
      · right
        exact ⟨m, hmj, hm⟩
    have hU_nonempty : (Set.univ ∩ U).Nonempty := ⟨0, Set.mem_univ 0, hj0⟩
    by_contra hky
    have hV_nonempty : (Set.univ ∩ V).Nonempty := ⟨y, Set.mem_univ y, ⟨k, hkj, hky⟩⟩
    obtain ⟨z, hz⟩ :=
      isPreconnected_univ U V hU_open hV_open hUV_sub hU_nonempty hV_nonempty
    rcases hz.2 with ⟨hzU, m, hmj, hzV⟩
    rcases mul_eq_zero.mp (hrow z i m j hmj) with hmz | hjz
    · exact hzV hmz
    · exact hzU hjz
  choose σ_fun hσ_fun using hcol_const
  let ν : Fin n → ℝ → ℝ := fun i t => v (Pi.single (σ_fun i) t) i
  have hν_eq : ∀ (y : Fin n → ℝ) (i : Fin n), v y i = ν i (y (σ_fun i)) := by
    intro y i
    let y' : Fin n → ℝ := Pi.single (σ_fun i) (y (σ_fun i))
    let d : Fin n → ℝ := y - y'
    have hdj : d (σ_fun i) = 0 := by
      simp [d, y', Pi.single_eq_same]
    have hd_fderiv : ∀ z : Fin n → ℝ, fderiv ℝ (fun z => v z i) z d = 0 := by
      intro z
      rw [hfderiv_sum i z d]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = σ_fun i
      · subst hk
        simp [hdj]
      · simp [hσ_fun i z k hk]
    let φ : ℝ → ℝ := fun t => v (y' + t • d) i
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
      intro t
      have hγ : HasDerivAt (fun t : ℝ => y' + t • d) d t := by
        simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add y'
      have hcomp := (hF_diff i (y' + t • d)).hasFDerivAt.comp_hasDerivAt t hγ
      rw [hd_fderiv (y' + t • d)] at hcomp
      exact hcomp
    have hφ_diff : Differentiable ℝ φ := fun t => (hφ_deriv t).differentiableAt
    have hφ_const := is_const_of_deriv_eq_zero hφ_diff (fun t => (hφ_deriv t).deriv) 1 0
    have hy'd : y' + (1 : ℝ) • d = y := by
      dsimp [d]
      rw [one_smul]
      abel
    have hφ1 : φ 1 = v y i := by
      dsimp [φ]
      rw [hy'd]
    have hφ0 : φ 0 = ν i (y (σ_fun i)) := by
      dsimp [φ, y', ν]
      rw [zero_smul, add_zero]
    exact hφ1.symm.trans (hφ_const.trans hφ0)
  have hσ_surj : Function.Surjective σ_fun := by
    intro j
    by_contra! hj
    have hv_eq : v (Pi.single j 1) = v 0 := by
      ext i
      rw [hν_eq (Pi.single j 1) i, hν_eq 0 i]
      have hne : σ_fun i ≠ j := hj i
      simp [Pi.single_eq_of_ne hne]
    have h10 : (Pi.single j 1 : Fin n → ℝ) j = (0 : Fin n → ℝ) j :=
      congr_fun (v.injective hv_eq) j
    simp [Pi.single_eq_same] at h10
  have hσ_bij : Function.Bijective σ_fun :=
    ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun hσ_bij
  refine ⟨σ, ν, fun i => ⟨?_, ?_⟩, fun y i => hν_eq y i⟩
  · intro a b hab
    have hv_ab : v (Pi.single (σ i) a) = v (Pi.single (σ i) b) := by
      ext k
      rw [hν_eq (Pi.single (σ i) a) k, hν_eq (Pi.single (σ i) b) k]
      by_cases hki : k = i
      · subst hki
        simpa [σ, ν, Pi.single_eq_same] using hab
      · have hσ_ne : σ_fun k ≠ σ i := fun h => hki (hσ_bij.1 h)
        simp [Pi.single_eq_of_ne hσ_ne]
    have hab' := congr_fun (v.injective hv_ab) (σ i)
    simpa [Pi.single_eq_same] using hab'
  · intro t
    refine ⟨v.symm (fun _ => t) (σ i), ?_⟩
    have ht : v (v.symm (fun _ => t)) i = t := by
      rw [v.apply_symm_apply]
    exact (hν_eq (v.symm (fun _ => t)) i).symm.trans ht

end NonlinearICAAux
