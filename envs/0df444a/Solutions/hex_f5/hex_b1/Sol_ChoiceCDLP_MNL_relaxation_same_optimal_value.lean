-- Prove2me | solution 1 for ChoiceCDLP.MNL.relaxation_same_optimal_value
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:22:06.744527+00:00
-- url     : https://prove2.me/submissions/7b49c718-b2fb-4792-9c6d-be1a38aa4f76

import Definitions.hex_87.hex_ca.Def_ChoiceCDLP_MNL_mnlObjective
import Definitions.hex_85.hex_01.Def_ChoiceCDLP_MNL_relaxedObjective
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
set_option autoImplicit false
noncomputable section
open ChoiceCDLP.MNL

private lemma vertex_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (hv : ∀ j, 0 < v j) (S : Finset ι) :
    (fun j => if j ∈ S then v j else 0) ∈ Set.Icc (0 : ι → ℝ) v := by
  classical
  constructor
  · intro j
    change 0 ≤ if j ∈ S then v j else 0
    by_cases hj : j ∈ S <;> simp [hj, (hv j).le]
  · intro j
    change (if j ∈ S then v j else 0) ≤ v j
    by_cases hj : j ∈ S <;> simp [hj, (hv j).le]

private lemma vertex_objective {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (v₀ : ℝ) (S : Finset ι) :
    relaxedObjective w v₀ (fun j => if j ∈ S then v j else 0) =
      mnlObjective v w v₀ S := by
  classical
  simp [relaxedObjective, mnlObjective, mul_ite, ← Finset.sum_filter]

private lemma relaxed_le_of_offer_bound {ι : Type*} [Fintype ι]
    (v w : ι → ℝ) (v₀ R : ℝ) (hv : ∀ j, 0 < v j) (hv₀ : 0 ≤ v₀)
    (hR : 0 ≤ R) (hbound : ∀ S : Finset ι, mnlObjective v w v₀ S ≤ R)
    (z : ι → ℝ) (hz : z ∈ Set.Icc 0 v) : relaxedObjective w v₀ z ≤ R := by
  classical
  have hlinear (S : Finset ι) : (∑ j ∈ S, (w j - R) * v j) ≤ R * v₀ := by
    by_cases hS : S.Nonempty
    · have hd : 0 < (∑ j ∈ S, v j) + v₀ :=
        add_pos_of_pos_of_nonneg (Finset.sum_pos (fun j _ => hv j) hS) hv₀
      have hb := (div_le_iff₀ hd).mp (hbound S)
      have he : (∑ j ∈ S, (w j - R) * v j) =
          (∑ j ∈ S, w j * v j) - R * (∑ j ∈ S, v j) := by
        simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [he]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using mul_nonneg hR hv₀
  let T : Finset ι := Finset.univ.filter fun j => R ≤ w j
  have hterm (j : ι) :
      (w j - R) * z j ≤ if R ≤ w j then (w j - R) * v j else 0 := by
    by_cases hj : R ≤ w j
    · rw [if_pos hj]
      exact mul_le_mul_of_nonneg_left (hz.2 j) (sub_nonneg.mpr hj)
    · rw [if_neg hj]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hj)) (hz.1 j)
  have hsum : (∑ j, (w j - R) * z j) ≤ R * v₀ := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
    have ht := hlinear T
    have he : (∑ j, if R ≤ w j then (w j - R) * v j else 0) =
        ∑ j ∈ T, (w j - R) * v j := by
      simp [T, Finset.sum_filter]
    rw [he] at h
    exact h.trans ht
  have hnum : (∑ j, w j * z j) ≤ R * ((∑ j, z j) + v₀) := by
    have he : (∑ j, (w j - R) * z j) = (∑ j, w j * z j) - R * (∑ j, z j) := by
      simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [he] at hsum
    linarith
  have hd : 0 ≤ (∑ j, z j) + v₀ := add_nonneg (Finset.sum_nonneg (fun j _ => hz.1 j)) hv₀
  rcases eq_or_lt_of_le hd with hd0 | hdpos
  · simp [relaxedObjective, ← hd0, hR]
  · exact (div_le_iff₀ hdpos).mpr hnum

open ChoiceCDLP.MNL in
theorem solution {ι : Type*} [Fintype ι] (v w : ι → ℝ) (v₀ : ℝ)
    (hv : ∀ j, 0 < v j) (hv₀ : 0 ≤ v₀) :
    ∃ M : ℝ, IsGreatest (relaxedObjective w v₀ '' Set.Icc 0 v) M ∧
      IsGreatest (Set.range (mnlObjective v w v₀)) M := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset ι))
    (mnlObjective v w v₀) (by simp)
  have hmax (B : Finset ι) : mnlObjective v w v₀ B ≤ mnlObjective v w v₀ S :=
    hS B (Finset.mem_univ B)
  have hR : 0 ≤ mnlObjective v w v₀ S := by
    simpa [mnlObjective] using hmax ∅
  refine ⟨mnlObjective v w v₀ S, ⟨?_, ?_⟩, ⟨⟨S, rfl⟩, ?_⟩⟩
  · exact ⟨_, vertex_mem_box v hv S, vertex_objective v w v₀ S⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact relaxed_le_of_offer_bound v w v₀ _ hv hv₀ hR hmax z hz
  · rintro _ ⟨B, rfl⟩
    exact hmax B
