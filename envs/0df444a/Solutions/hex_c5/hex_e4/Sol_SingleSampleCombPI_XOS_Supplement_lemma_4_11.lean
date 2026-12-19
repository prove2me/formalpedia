-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_4_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:40.976482+00:00
-- url     : https://prove2.me/submissions/d3f6ee8e-6e74-4c73-a841-91cc3bbfba17

import Mathlib
import Definitions.hex_49.hex_ba.Def_SingleSampleCombPI_XOS_Supplement_GreedyDR

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private lemma mass_nonneg {m : ℕ} (H : FrozenHistory m) (j : Fin m) (w : ℝ) :
    0 ≤ layerMass H j w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (e.amount.2 j).1 (by split <;> norm_num)

private lemma mass_append {m : ℕ} (H K : FrozenHistory m) (j : Fin m) (w : ℝ) :
    layerMass (H ++ K) j w = layerMass H j w + layerMass K j w := by
  simp [layerMass]

private lemma mass_integrable {m : ℕ} (H : FrozenHistory m) (j : Fin m) (F : ℝ → ℝ)
    (h0 : F 0 = 0) : IntegrableOn (fun w => F (layerMass H j w)) (Set.Ioi 0) := by
  induction H generalizing F with
  | nil => simp [layerMass, h0]
  | cons a H ih =>
    let I := Set.Iic (a.price j)
    have hi : MeasurableSet I := measurableSet_Iic
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    have hμ : μ I ≠ ⊤ := by
      unfold μ I
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
      simp [Real.volume_Ioc]
    have hf : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w)) I μ := by
      have h := (ih (fun t => F (a.amount.1 j + t) - F (a.amount.1 j)) (by simp))
      have h' : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w) - F (a.amount.1 j)) I μ :=
        Integrable.integrableOn h
      simpa [Pi.add_def] using h'.add (integrableOn_const (C := F (a.amount.1 j)) hμ)
    have hg : IntegrableOn (fun w => F (layerMass H j w)) Iᶜ μ :=
      Integrable.integrableOn (ih F h0)
    have hfun : (fun w => F (layerMass (a::H) j w)) = I.piecewise
        (fun w => F (a.amount.1 j + layerMass H j w)) (fun w => F (layerMass H j w)) := by
      funext w
      by_cases h : w ≤ a.price j <;> simp [layerMass, I, Set.piecewise, h]
    rw [hfun]
    exact Integrable.piecewise hi hf hg

private lemma gamma_pos : 0 < gamma := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma split_int {m : ℕ} (H : FrozenHistory m) (j : Fin m) :
    IntegrableOn (fun w => splitFunction (a6Layer H j w)) (Set.Ioi 0) :=
  mass_integrable H j (fun t => splitFunction (min 1 t)) (by simp [splitFunction])

private lemma alpha_mono {m : ℕ} (H K : FrozenHistory m) : a6Alpha H ≤ a6Alpha (H ++ K) := by
  intro j
  refine integral_mono (split_int H j) (split_int (H ++ K) j) ?_
  intro w
  apply div_le_div_of_nonneg_right _ gamma_pos.le
  refine sub_le_sub ?_ le_rfl
  apply Real.exp_le_exp.mpr
  refine sub_le_sub ?_ le_rfl
  unfold a6Layer
  rw [mass_append]
  exact min_le_min le_rfl (le_add_of_nonneg_right (mass_nonneg K j w))

theorem solution {n m : ℕ} (v : Fin n → Vec m → ℝ)
    (hv : ∀ i, DRConcave (v i)) (ρ : Equiv.Perm (Fin n)) (x : Fin n → Cube m)
    (hx : A6Trace v ρ x) : ∀ i, ∀ y : Cube m,
    v i y.1 ≤ a6Beta v ρ x i + dot (a6Alpha (a6History v ρ x n)) y.1 := by
  intro i y
  obtain ⟨k, rfl⟩ := ρ.surjective i
  have step : a6History v ρ x (k.val + 1) =
      a6History v ρ x k.val ++ [freeze (drBuyer (v (ρ k))) (x (ρ k))] := by
    unfold a6History
    rw [List.take_succ_eq_append_getElem (by simpa using k.isLt : k.val < (List.finRange n).length)]
    simp
  have h := hx k y
  rw [← step] at h
  let K := ((List.finRange n).drop (k.val + 1)).map
    (fun l => freeze (drBuyer (v (ρ l))) (x (ρ l)))
  have full : a6History v ρ x n = a6History v ρ x (k.val+1) ++ K := by
    unfold a6History K
    rw [← List.map_append, List.take_append_drop, List.take_of_length_le (by simp)]
  have hm : dot (a6Alpha (a6History v ρ x (k.val+1))) y.1 ≤
      dot (a6Alpha (a6History v ρ x n)) y.1 := by
    rw [full]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (alpha_mono _ K j) (y.2 j).1
  unfold a6Beta
  rw [Equiv.symm_apply_apply]
  linarith only [h, hm]
