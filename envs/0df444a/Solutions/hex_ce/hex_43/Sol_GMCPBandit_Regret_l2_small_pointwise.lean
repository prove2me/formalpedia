-- Prove2me | solution 1 for GMCPBandit.Regret.l2_small_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:09.222757+00:00
-- url     : https://prove2.me/submissions/cc75c414-3a79-41d0-87f4-16d3de15cd0c

import Mathlib

open MeasureTheory Metric

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (xmax r : ℝ)
    (hr : 0 < r) (hsupp : PX {x | ¬ ∀ i, |x i| ≤ xmax} = 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ (φ : (Fin d → ℝ) → ℝ) (δ : ℝ), 0 < δ →
      (∀ x y, dist x y < r → |φ x - φ y| ≤ δ / 2) →
      ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX < ENNReal.ofReal ((δ / 2) ^ 2 * p) →
      PX {x | δ < |φ x|} = 0 := by
  classical
  set Kb : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ xmax} with hKb
  have hKc : IsCompact Kb := by
    have : Kb = Set.pi Set.univ (fun _ => Set.Icc (-xmax) xmax) := by
      ext x
      exact ⟨fun h i _ => abs_le.mp (h i), fun h i => abs_le.mpr (h i (Set.mem_univ _))⟩
    rw [this]; exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover (fun y => ball y (r / 2))
    (fun y _ => ball_mem_nhds y (by linarith))
  set tp := t.filter (fun y => 0 < PX (ball y (r / 2))) with htp
  set p' : ENNReal := min (tp.inf (fun y => PX (ball y (r / 2)))) 1 with hp'
  have hp'pos : 0 < p' := by
    rw [hp', lt_min_iff]
    refine ⟨?_, one_pos⟩
    rw [Finset.lt_inf_iff (by simp)]
    intro y hy
    exact (Finset.mem_filter.mp hy).2
  have hp'top : p' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨p'.toReal, ENNReal.toReal_pos hp'pos.ne' hp'top, ?_⟩
  intro φ δ hδ hφ hint
  by_contra hne
  set S := {x | δ < |φ x|} with hS
  have hSK : PX (S ∩ Kb) ≠ 0 := by
    intro h0
    apply hne
    have : S ⊆ (S ∩ Kb) ∪ Kbᶜ := by
      intro x hx
      by_cases hk : x ∈ Kb
      · exact Or.inl ⟨hx, hk⟩
      · exact Or.inr hk
    refine le_antisymm ((measure_mono this).trans ((measure_union_le _ _).trans ?_)) bot_le
    rw [h0, zero_add]
    exact (le_of_eq hsupp)
  have hsub : S ∩ Kb ⊆ ⋃ y ∈ t, S ∩ ball y (r / 2) := by
    intro x ⟨hxS, hxK⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hxK)
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hxS, hxy⟩
  have : ∃ y ∈ t, PX (S ∩ ball y (r / 2)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hSK
    exact le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le t _).trans
      (le_of_eq (Finset.sum_eq_zero hall)))) bot_le
  obtain ⟨y, hyt, hy⟩ := this
  have hball : 0 < PX (ball y (r / 2)) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr hy) (measure_mono Set.inter_subset_right)
  have hytp : y ∈ tp := Finset.mem_filter.mpr ⟨hyt, hball⟩
  obtain ⟨x0, hx0S, hx0b⟩ : (S ∩ ball y (r / 2)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h => hy (by rw [h, measure_empty]))
  -- on the ball, φ² > (δ/2)²
  have hpt : ∀ z, (ball y (r / 2)).indicator (fun _ => ENNReal.ofReal ((δ / 2) ^ 2)) z ≤
      ENNReal.ofReal (φ z ^ 2) := by
    intro z
    by_cases hz : z ∈ ball y (r / 2)
    · rw [Set.indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      have hd : dist z x0 < r := by
        have h1 := mem_ball.mp hz
        have h2 := mem_ball.mp hx0b
        calc dist z x0 ≤ dist z y + dist y x0 := dist_triangle _ _ _
          _ < r / 2 + r / 2 := by rw [dist_comm y x0]; exact add_lt_add h1 h2
          _ = r := by ring
      have h3 := hφ z x0 hd
      have h4 : δ < |φ x0| := hx0S
      have h5 : δ / 2 ≤ |φ z| := by
        have := abs_sub_abs_le_abs_sub (φ x0) (φ z)
        rw [abs_sub_comm] at h3
        linarith
      rw [← sq_abs (φ z)]
      exact pow_le_pow_left₀ (by linarith) h5 2
    · rw [Set.indicator_of_notMem hz]; exact bot_le
  have hlow : ENNReal.ofReal ((δ / 2) ^ 2 * p'.toReal) ≤ ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX := by
    calc ENNReal.ofReal ((δ / 2) ^ 2 * p'.toReal)
        = ENNReal.ofReal ((δ / 2) ^ 2) * p' := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hp'top]
      _ ≤ ENNReal.ofReal ((δ / 2) ^ 2) * PX (ball y (r / 2)) := by
          gcongr
          exact (min_le_left _ _).trans (Finset.inf_le hytp)
      _ = ∫⁻ x, (ball y (r / 2)).indicator (fun _ => ENNReal.ofReal ((δ / 2) ^ 2)) x ∂PX := by
          rw [lintegral_indicator_const measurableSet_ball]
      _ ≤ ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂PX := lintegral_mono hpt
  exact absurd hint (not_lt.mpr hlow)

