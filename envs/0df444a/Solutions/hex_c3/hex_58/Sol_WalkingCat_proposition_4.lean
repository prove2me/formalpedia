-- Prove2me | solution 1 for WalkingCat.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:03:59.634812+00:00
-- url     : https://prove2.me/submissions/63379f02-be40-445b-a811-fc65cc0c7a4a

import Definitions.hex_14.hex_bc.Def_WalkingCat_SyncSECTime

open MeasureTheory WalkingCat
open scoped BigOperators

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) [NeZero N] (M : Fin N → Ω → ℕ)
    (hM_int : ∀ i, Integrable (fun ω => (M i ω : ℝ)) P)
    (m_reload : ℝ) (hm : ∀ i, ∫ ω, (M i ω : ℝ) ∂P = m_reload)
    (T₀ : ℝ) (C : Fin N → Ω → ℝ) (hC_meas : ∀ i, Measurable (C i))
    (hC_nonneg : ∀ i ω, 0 ≤ C i ω)
    (hC_le : ∀ i ω, C i ω ≤ T₀ + 3 / 20 * (M i ω : ℝ)) :
    syncSECTime P C ≤ T₀ + 3 / 20 * (N : ℝ) * m_reload ∧
      (0 < T₀ → (syncSECTime P C - T₀) / T₀ ≤ 3 * (N : ℝ) * m_reload / (20 * T₀)) := by
  let latest (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => C i ω)
  let reloads (ω : Ω) : ℝ := ∑ i, (M i ω : ℝ)
  have le_latest (ω : Ω) (i : Fin N) : C i ω ≤ latest ω :=
    Finset.le_sup' (fun j => C j ω) (Finset.mem_univ i)
  have latest_meas : Measurable latest := by
    have heq : latest = fun ω => ⨆ i, C i ω := by
      funext ω
      apply le_antisymm
      · apply (Finset.sup'_le_iff _ _).2
        intro i _
        exact le_ciSup (Set.finite_range (fun j => C j ω)).bddAbove i
      · exact ciSup_le (le_latest ω)
    rw [heq]
    exact Measurable.iSup hC_meas
  have pointwise (ω : Ω) : latest ω ≤ T₀ + 3 / 20 * reloads ω := by
    apply (Finset.sup'_le_iff _ _).2
    intro i _
    have hcount : (M i ω : ℝ) ≤ reloads ω :=
      Finset.single_le_sum (f := fun j => (M j ω : ℝ))
        (fun j _ => Nat.cast_nonneg (M j ω)) (Finset.mem_univ i)
    exact (hC_le i ω).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hcount (by norm_num : 0 ≤ (3 / 20 : ℝ))) T₀)
  have reloads_int : Integrable reloads P :=
    integrable_finsetSum Finset.univ (fun i _ => hM_int i)
  have scaled_int : Integrable (fun ω => (3 / 20 : ℝ) * reloads ω) P :=
    reloads_int.const_mul _
  have bound_int : Integrable (fun ω => T₀ + 3 / 20 * reloads ω) P :=
    (integrable_const T₀).add scaled_int
  have latest_int : Integrable latest P := by
    apply bound_int.mono' latest_meas.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin N))
    rw [Real.norm_of_nonneg ((hC_nonneg i ω).trans (le_latest ω i))]
    exact pointwise ω
  have bound : syncSECTime P C ≤ T₀ + 3 / 20 * (N : ℝ) * m_reload := by
    calc
      syncSECTime P C = ∫ ω, latest ω ∂P := rfl
      _ ≤ ∫ ω, T₀ + 3 / 20 * reloads ω ∂P := integral_mono latest_int bound_int pointwise
      _ = T₀ + 3 / 20 * (N : ℝ) * m_reload := by
        rw [integral_add (integrable_const T₀) scaled_int, integral_const_mul]
        simp only [reloads, integral_finsetSum Finset.univ (fun i _ => hM_int i), hm]
        simp [mul_assoc]
  refine ⟨bound, fun hT₀ => ?_⟩
  calc
    (syncSECTime P C - T₀) / T₀ ≤ (3 / 20 * (N : ℝ) * m_reload) / T₀ :=
      div_le_div_of_nonneg_right (by linarith) hT₀.le
    _ = 3 * (N : ℝ) * m_reload / (20 * T₀) := by
      field_simp [ne_of_gt hT₀]
