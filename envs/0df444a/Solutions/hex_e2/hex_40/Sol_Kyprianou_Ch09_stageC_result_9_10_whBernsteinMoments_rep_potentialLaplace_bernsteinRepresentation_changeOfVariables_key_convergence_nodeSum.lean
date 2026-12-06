-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_nodeSum
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T23:33:11.32214+00:00
-- url     : https://prove2.me/submissions/cce0197f-8fed-453b-bbf7-e2ef614b5faf

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

/-- Restricting the Hausdorff approximant measure
`γ = ∑ k, (w k).toNNReal • δ_{k/m}` to `Ioi 0` kills exactly the atoms at
nonpositive nodes: the restricted measure is the same sum with each Dirac
mass replaced by `0` at nodes `k/m ∉ Ioi 0`. -/
theorem gamma_restrict_Ioi (m : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioi 0)
      = ∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
          (if ((k : ℝ) / m) ∈ Set.Ioi 0 then Measure.dirac ((k : ℝ) / m) else 0) := by
  classical
  ext s hs
  rw [MeasureTheory.Measure.restrict_apply hs, MeasureTheory.Measure.finsetSum_apply,
    MeasureTheory.Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hak : ((k : ℝ) / m) ∈ Set.Ioi 0
  · rw [if_pos hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, MeasureTheory.Measure.dirac_apply]
    by_cases has : ((k : ℝ) / m) ∈ s
    · rw [Set.indicator_of_mem (Set.mem_inter has hak), Set.indicator_of_mem has]
    · rw [Set.indicator_of_notMem (fun h => has h.1), Set.indicator_of_notMem has]
  · rw [if_neg hak, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply, Set.indicator_of_notMem (fun h => hak h.2)]
    simp

/-- Node bound: every node `k/m` with `k ≤ m` lies in `[0, 1]`. -/
theorem node_le_one (m k : ℕ) (hk : k ∈ Finset.range (m + 1)) : (k : ℝ) / m ≤ 1 := by
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases eq_or_ne m 0 with rfl | hm0
  · have hk0 : k = 0 := by omega
    rw [hk0]; simp
  · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    rw [div_le_iff₀ hmpos, one_mul]
    exact Nat.cast_le.2 hkm

/-- The bad set for the `-log` pushforward is `γ`-null: no node of `γ` in
`Ioi 0` maps into `Iio 0`, since nodes lie in `(0, 1]` and `-log` is
nonnegative there. -/
theorem gamma_preimage_Iio (m : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m))
      ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0) = 0 := by
  rw [MeasureTheory.Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hnotmem : ((k : ℝ) / m) ∉ (fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 ∩ Set.Ioi 0 := by
    intro hmem
    have h1 : -Real.log ((k : ℝ) / m) < 0 := hmem.1
    have h2 : Real.log ((k : ℝ) / m) ≤ 0 :=
      Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (node_le_one m k hk)
    linarith
  rw [MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply,
    Set.indicator_of_notMem hnotmem]
  simp

/-- The node-sum evaluation: for nonnegative weights `w`, the Laplace
integral of the density-free Post–Widder pushforward `σ' = (-log) * (γ.restrict (Ioi 0))`
is the explicit node sum `∑ k, w k * (k/m)^θ`. Pure measure plumbing:
the Bochner integral is converted to a Lebesgue integral, pushed through
`-log` (the `Ici 0` indicator is discharged almost everywhere since no
node maps into `Iio 0`), and evaluated on the finite Dirac sum; the
`k = 0` atom is removed by the restriction and its right-hand term
vanishes as `(0:ℝ)^θ = 0`. -/
theorem nodesum_eval (m : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (θ : ℝ) (hθ : 0 < θ) :
    ∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂(Measure.map (fun u : ℝ => -Real.log u)
      ((∑ k ∈ Finset.range (m + 1), (w k).toNNReal • Measure.dirac ((k : ℝ) / m)).restrict
        (Set.Ioi 0)))
    = ∑ k ∈ Finset.range (m + 1), w k * ((k : ℝ) / m) ^ θ := by
  classical
  set γ : Measure ℝ := ∑ k ∈ Finset.range (m + 1), (w k).toNNReal •
    Measure.dirac ((k : ℝ) / m) with hγ_def
  have hφ_meas : Measurable (fun u : ℝ => -Real.log u) := Real.measurable_log.neg
  have hg_meas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-θ * t))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)
  have hνbad : (γ.restrict (Set.Ioi 0)) ((fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0) = 0 := by
    rw [hγ_def, MeasureTheory.Measure.restrict_apply (hφ_meas measurableSet_Iio)]
    exact gamma_preimage_Iio m w
  calc ∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂(Measure.map (fun u : ℝ => -Real.log u)
          (γ.restrict (Set.Ioi 0)))
      = (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * t))
          ∂(Measure.map (fun u : ℝ => -Real.log u) (γ.restrict (Set.Ioi 0)))).toReal := by
        apply MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        · exact Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)
        · exact (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable
    _ = (∫⁻ u, ENNReal.ofReal (Real.exp (-θ * (-Real.log u)))
          ∂(γ.restrict (Set.Ioi 0))).toReal := by
        congr 1
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ici,
          MeasureTheory.lintegral_map (hg_meas.indicator measurableSet_Ici) hφ_meas]
        apply MeasureTheory.lintegral_congr_ae
        have h0 : ∀ᵐ u ∂(γ.restrict (Set.Ioi 0)),
            u ∉ (fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 := by
          have hset : {u : ℝ | ¬ u ∉ (fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0}
              = (fun u : ℝ => -Real.log u) ⁻¹' Set.Iio 0 := by
            ext u; simp
          rwa [MeasureTheory.ae_iff, hset]
        filter_upwards [h0] with u hu
        exact Set.indicator_of_mem
          (Set.mem_Ici.2 (le_of_not_gt (fun h => hu h))) _
    _ = (∑ k ∈ Finset.range (m + 1), (if ((k : ℝ) / m) ∈ Set.Ioi 0
          then (w k).toNNReal • ENNReal.ofReal (((k : ℝ) / m) ^ θ) else 0)).toReal := by
        congr 1
        rw [hγ_def, gamma_restrict_Ioi, MeasureTheory.lintegral_finsetSum_measure]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hak : ((k : ℝ) / m) ∈ Set.Ioi 0
        · conv_lhs => rw [if_pos hak]
          conv_rhs => rw [if_pos hak]
          rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac]
          congr 1
          have hakpos : 0 < (k : ℝ) / m := hak
          rw [show -θ * (-Real.log ((k : ℝ) / m)) = Real.log ((k : ℝ) / m) * θ by ring,
            ← Real.rpow_def_of_pos hakpos]
        · conv_rhs => rw [if_neg hak]
          rw [if_neg hak, smul_zero, MeasureTheory.lintegral_zero_measure]
    _ = ∑ k ∈ Finset.range (m + 1), w k * ((k : ℝ) / m) ^ θ := by
        rw [ENNReal.toReal_sum]
        · apply Finset.sum_congr rfl
          intro k _
          by_cases hak : ((k : ℝ) / m) ∈ Set.Ioi 0
          · rw [if_pos hak, ENNReal.toReal_smul,
              ENNReal.toReal_ofReal (Real.rpow_nonneg
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) θ),
              NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw k)]
          · rw [if_neg hak]
            have ha0 : ((k : ℝ) / m) = 0 :=
              le_antisymm (le_of_not_gt (fun h => hak h))
                (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            rw [ha0, Real.zero_rpow hθ.ne']
            simp
        · intro k _
          by_cases hak : ((k : ℝ) / m) ∈ Set.Ioi 0
          · rw [if_pos hak, ENNReal.smul_def, smul_eq_mul]
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
          · rw [if_neg hak]
            exact ENNReal.zero_ne_top

end Kyprianou.Ch09

theorem solution :
    ∀ (f : ℝ → ℝ) (x θ : ℝ) (m : ℕ), 0 < θ →
      (∀ k : ℕ, 0 ≤ ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
        ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))))) →
      ∫ t in Set.Ici (0 : ℝ), Real.exp (-θ * t) ∂(Measure.map (fun u : ℝ => -Real.log u)
        ((∑ k ∈ Finset.range (m + 1), (((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1),
          (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ))))).toNNReal •
          Measure.dirac ((k : ℝ) / m)).restrict (Set.Ioi 0)))
      = ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1),
          (-1 : ℝ) ^ i * ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))) *
          ((k : ℝ) / m) ^ θ := by
  intro f x θ m hθ hw
  exact Kyprianou.Ch09.nodesum_eval m
    (fun k => (m.choose k : ℝ) * (∑ i ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ i *
      ((m - k).choose i : ℝ) * f (x + (k : ℝ) + (i : ℝ)))) hw θ hθ
