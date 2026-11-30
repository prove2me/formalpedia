-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.theorem_21_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:37.43174+00:00
-- url     : https://prove2.me/submissions/bdbe9174-1bb9-4629-b053-c24c4e8bbd3e

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement

/-- Counterexample to Theorem 21, p. 27, in dimension one: θ=3/4, exact regression, uniform Y, c(z,y)=y. The law of the iterated logarithm gives failure infinitely often. See DISPROOF.md. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → ℝ) (hiid : ProbabilityTheory.iIndepFun U P)
    (hmeas : ∀ i, Measurable (U i))
    (hlaw : ∀ i, Measure.map (U i) P = volume.restrict (Set.Icc (0 : ℝ) 1))
    (C : ℝ) (hC : 0 < C) :
    P {ω | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      (1 / 2 : ℝ) ≤ uniformRobustValue (counterRadius C n) (fun i : Fin n => U i ω)} = 0 := by
        classical
        have hident : ∀ i, ProbabilityTheory.IdentDistrib (U i) (U 0) P P := fun i =>
          ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, (hlaw i).trans (hlaw 0).symm⟩
        have hbound : ∀ i, ∀ᵐ ω ∂P, U i ω ∈ Set.Icc (0 : ℝ) 1 := by
          intro i
          have h : ∀ᵐ x ∂(P.map (U i)), x ∈ Set.Icc (0 : ℝ) 1 := by
            rw [hlaw i]
            exact ae_restrict_mem measurableSet_Icc
          exact (ae_map_iff (hmeas i).aemeasurable measurableSet_Icc).mp h
        have hLp : MemLp (U 0) 2 P := by
          apply MemLp.of_bound (hmeas 0).aestronglyMeasurable 1
          filter_upwards [hbound 0] with ω hω
          simpa [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
        have hmean : ∫ ω, U 0 ω ∂P = (1 / 2 : ℝ) := by
          change ∫ ω, id (U 0 ω) ∂P = (1 / 2 : ℝ)
          rw [← integral_map (hmeas 0).aemeasurable aestronglyMeasurable_id, hlaw 0,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          simpa only [id_eq] using (by norm_num [integral_id] : (∫ x : ℝ in (0 : ℝ)..1, x) = 1 / 2)
        let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, (U i ω - 1 / 2)
        let a : ℕ → ℝ := fun n => (Real.sqrt n)⁻¹
        have ha : Tendsto a atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        let T : Set Ω := {ω | Tendsto (fun n => min (a n * S n ω) 0) atTop (𝓝 0)}
        have htail : MeasurableSet[limsup (fun i => MeasurableSpace.comap (U i) inferInstance) atTop] T := by
          rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
          intro m
          let M : MeasurableSpace Ω := ⨆ j ≥ m, MeasurableSpace.comap (U j) inferInstance
          let R : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.Ico m n, (U i ω - 1 / 2)
          have hR : ∀ n, Measurable[M] (R n) := by
            intro n
            apply Finset.measurable_sum
            intro i hi
            have hle : MeasurableSpace.comap (U i) inferInstance ≤ M :=
              le_iSup_of_le i (le_iSup_of_le (Finset.mem_Ico.mp hi).1 le_rfl)
            exact (measurable_iff_comap_le.mpr hle).sub_const _
          have heq : T = {ω | Tendsto (fun n => min (a n * R n ω) 0) atTop (𝓝 0)} := by
            ext ω
            have hdiff : Tendsto (fun n => a n * S m ω) atTop (𝓝 0) := by
              simpa using ha.mul_const (S m ω)
            have hsplit : ∀ᶠ n in atTop, a n * S n ω = a n * R n ω + a n * S m ω := by
              filter_upwards [eventually_ge_atTop m] with n hn
              dsimp [S, R]
              rw [← Finset.sum_range_add_sum_Ico _ hn]
              ring
            have hle : ∀ n, |min (a n * S n ω) 0 - min (a n * R n ω) 0| ≤
                |a n * S n ω - a n * R n ω| := by
              intro n
              simpa using abs_min_sub_min_le_max (a n * S n ω) 0 (a n * R n ω) 0
            have hd : Tendsto (fun n => min (a n * S n ω) 0 - min (a n * R n ω) 0)
                atTop (𝓝 0) := by
              have hsub : Tendsto (fun n => a n * S n ω - a n * R n ω) atTop (𝓝 0) := by
                apply Tendsto.congr' _ hdiff
                filter_upwards [hsplit] with n hn
                simp [hn]
              exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hle n)
                (by simpa using hsub.abs)
            change Tendsto _ _ _ ↔ Tendsto _ _ _
            constructor
            · intro h
              simpa using h.sub hd
            · intro h
              simpa using h.add hd
          rw [heq]
          exact measurableSet_tendsto (𝓝 (0 : ℝ))
            (fun n => ((hR n).const_mul (a n)).min measurable_const)
        have hzeroone : P T = 0 ∨ P T = 1 :=
          ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
            (fun i => (hmeas i).comap_le) hiid.iIndep htail
        have hTmeas : MeasurableSet T :=
          (limsup_le_iSup.trans (iSup_le fun i => (hmeas i).comap_le)) _ htail
        have hvar : ProbabilityTheory.variance (U 0) P ≠ 0 := by
          intro hv
          have he := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hLp hv
          have hemap : P.map (U 0) = P.map (fun _ : Ω => ∫ ω, U 0 ω ∂P) :=
            Measure.map_congr he
          rw [hlaw 0] at hemap
          have hh := congrArg (fun μ : Measure ℝ => μ {∫ ω, U 0 ω ∂P}) hemap
          simp at hh
        have hTzero : P T = 0 := by
          rcases hzeroone with h | h
          · exact h
          have hae : ∀ᵐ ω ∂P, Tendsto (fun n => min (a n * S n ω) 0) atTop (𝓝 0) :=
            (mem_ae_iff_prob_eq_one hTmeas).mpr h
          let G := ProbabilityTheory.gaussianReal 0 (ProbabilityTheory.variance (U 0) P).toNNReal
          have : IsProbabilityMeasure G := by dsimp [G]; infer_instance
          have hG : ProbabilityTheory.HasLaw (id : ℝ → ℝ) G G := ⟨aemeasurable_id, Measure.map_id⟩
          have hCLT := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hG hLp hiid hident
          have hS : ∀ n ω, a n * S n ω = (Real.sqrt n)⁻¹ *
              ((∑ i ∈ Finset.range n, U i ω) - n * ∫ ω, U 0 ω ∂P) := by
            intro n ω
            simp [a, S, Finset.sum_sub_distrib, hmean]
          have hCLT' : TendstoInDistribution (fun n ω => min (a n * S n ω) 0)
              atTop (fun x : ℝ => min x 0) (fun _ => P) G := by
            simpa only [Function.comp_def, id_eq, ← hS] using
              hCLT.continuous_comp (g := fun x : ℝ => min x 0) (by fun_prop)
          have hconv : TendstoInDistribution (fun n ω => min (a n * S n ω) 0)
              atTop (fun _ : Ω => (0 : ℝ)) (fun _ => P) P :=
            tendstoInDistribution_of_ae_tendsto (fun n => by dsimp [a, S]; fun_prop)
              aemeasurable_const hae
          have hm := tendstoInDistribution_unique _ hCLT' hconv
          have hz : G (Set.Iio (0 : ℝ)) = 0 := by
            have hh := congrArg (fun μ : Measure ℝ => μ (Set.Iio (0 : ℝ))) hm
            rw [Measure.map_apply
              (show Measurable (fun x : ℝ => min x 0) from by fun_prop) measurableSet_Iio] at hh
            have hpre : (fun x : ℝ => min x 0) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
              ext x
              simp only [Set.mem_preimage, Set.mem_Iio, min_lt_iff, lt_self_iff_false, or_false]
            rw [hpre] at hh
            simpa using hh
          have hv : (ProbabilityTheory.variance (U 0) P).toNNReal ≠ 0 := by
            exact ne_of_gt (Real.toNNReal_pos.mpr
              (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) (Ne.symm hvar)))
          have habs := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hv
          have hh : volume (Set.Iio (0 : ℝ)) = 0 := habs hz
          simp at hh
        have hrad : Tendsto (fun n => a n * (n : ℝ) * counterRadius C n) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
              tendsto_natCast_atTop_atTop
          have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
              tendsto_natCast_atTop_atTop
          have heq : ∀ᶠ n : ℕ in atTop, a n * (n : ℝ) * counterRadius C n =
              2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) + C * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
            have hs : a n * (n : ℝ) = Real.sqrt n := by
              dsimp [a]
              field_simp
              nlinarith [Real.sq_sqrt hnpos.le]
            rw [hs, Real.sqrt_eq_rpow]
            dsimp [counterRadius]
            rw [mul_add]
            have hp (r : ℝ) : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ r =
                (n : ℝ) ^ (1 / 2 + r : ℝ) := (Real.rpow_add hnpos _ _).symm
            calc
              _ = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) +
                  C * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
              _ = _ := by rw [hp, hp]; norm_num
          have hlim := (h1.const_mul 2).add (h2.const_mul C)
          simp only [mul_zero, add_zero] at hlim
          exact hlim.congr' (heq.mono fun _ h => h.symm)
        apply measure_mono_null (t := T) _ hTzero
        rintro ω ⟨N, hN⟩
        change Tendsto (fun n => min (a n * S n ω) 0) atTop (𝓝 0)
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hrad.neg)
          tendsto_const_nhds _ (Filter.Eventually.of_forall fun n => min_le_right _ _)
        filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hrpos : 0 ≤ counterRadius C n := by dsimp [counterRadius]; positivity
        have havg : uniformRobustValue (counterRadius C n) (fun i : Fin n => U i ω) ≤
            (n : ℝ)⁻¹ * ((∑ i ∈ Finset.range n, U i ω) + n * counterRadius C n) := by
          dsimp [uniformRobustValue]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnpos.le)
          calc
            _ ≤ ∑ i : Fin n, (U i ω + counterRadius C n) :=
              Finset.sum_le_sum fun i _ => min_le_right _ _
            _ = _ := by
              rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => U i ω)]
              simp
        have hsum : -(n : ℝ) * counterRadius C n ≤ S n ω := by
          have hh := le_trans (hN n hn hn1) havg
          dsimp [S]
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have := (le_inv_mul_iff₀ hnpos).mp hh
          linarith
        apply le_min
        · have hh := mul_le_mul_of_nonneg_left hsum (by dsimp [a]; positivity : 0 ≤ a n)
          nlinarith
        · have : 0 ≤ a n * (n : ℝ) * counterRadius C n := by dsimp [a]; positivity
          linarith
