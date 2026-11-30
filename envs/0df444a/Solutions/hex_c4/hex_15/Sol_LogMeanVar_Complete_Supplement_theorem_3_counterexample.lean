-- Prove2me | solution 1 for LogMeanVar.Complete.Supplement.theorem_3_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:33.165186+00:00
-- url     : https://prove2.me/submissions/7906c1c9-656a-4070-b50e-7c1f523b3300

import Definitions.hex_68.hex_90.Def_LogMeanVar_Complete_Supplement_Countermodels

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

open LogMeanVar
open LogMeanVar.Complete
open LogMeanVar.Complete.Supplement

/-- Dai, Jin, Kou, Xu, A Dynamic Mean-Variance Analysis for Log Returns,
SSRN 3437268 (version of Aug 2019), pp.18–19, Theorem 3 (corrected: counterexample
to sufficiency of the printed hypotheses at ρ=0). See DISPROOF.md for the calculation.
With μ=r=exp(x⁴), σ=γ=T=1 and X=B^X, θ is identically zero. The two hypotheses
hold, using the source-supported cancelled exponent at ρ=0. The policy (14) is
zero and satisfies the printed A_t condition, but its actual SDE return is not
integrable. Its expectation is +∞, not Lean's default-zero real integral.
Formalization Note: all-path continuous Brownian versions are used only to exhibit
a counterexample. The model's coefficients are continuous in both variables.
This statement replaces the whole false conjunction (14)–(19); it does not claim
that the individual formulas fail under sufficient additional hypotheses. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B W : ℝ≥0 → Ω → ℝ) (hNoise : CorrelatedNoise P F B W 0)
    (hWcont : ∀ ω, Continuous (fun u => W u ω)) :
    growthModel.Standing ∧
    growthModel.AdaptedAlong F (growthState W) ∧
    IsState growthModel P F W (growthState W) ∧
    IsReturn growthModel P F B (growthState W) (fun _ _ _ => 0)
      0 (fun _ => 0) (growthReturn W) ∧
    PrintedAdmissible growthModel P F (growthState W) (growthReturn W) (fun _ _ _ => 0) 0 ∧
    (∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (((growthModel.μ s (growthState W s ω) -
        growthModel.r s (growthState W s ω)) / growthModel.σ s (growthState W s ω)) ^ 2)
      ∂volume ∂P) = 0 ∧
    Integrable (growthExponential W 0) P ∧
    (∫⁻ ω, ENNReal.ofReal (growthExponential W 0 ω) ∂P) = 1 ∧
    (∀ s ∈ Set.Ioc (0 : ℝ) 1,
      (∫⁻ ω, ENNReal.ofReal (Real.exp (W s.toNNReal ω ^ 4)) ∂P) = ⊤) ∧
    (∫⁻ ω, ENNReal.ofReal (growthReturn W 1 ω) ∂P) = ⊤ ∧
    ¬Integrable (growthReturn W 1) P ∧ ¬MemLp (growthReturn W 1) 2 P := by
      obtain ⟨-, hB, hW, -⟩ := hNoise
      obtain ⟨hWb, hWm, -⟩ := hW
      have hWmeas : ∀ t, Measurable (W t) := fun t => ((hWm t).mono (F.le t)).measurable
      -- continuity of the rate paths
      have hrc : ∀ ω, Continuous (fun s : ℝ => Real.exp (W s.toNNReal ω ^ 4)) := fun ω =>
        Real.continuous_exp.comp (((hWcont ω).comp continuous_real_toNNReal).pow 4)
      have hrexp : ∀ ω : Ω, growthExponential W 0 ω = 1 := by
        intro ω; simp [growthExponential]
      have hexpfun : growthExponential W 0 = fun _ => (1 : ℝ) := funext hrexp
      -- the fourth-exponential moment is infinite
      have hinf : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (∫⁻ ω, ENNReal.ofReal (Real.exp (W s.toNNReal ω ^ 4)) ∂P) = ⊤ := by
        intro s hs
        have hlaw := hWb.toIsPreBrownianReal.hasLaw_eval s.toNNReal
        have hfm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 4))) := by fun_prop
        have hv : s.toNNReal ≠ 0 := by
          have := hs.1
          simp [Real.toNNReal_eq_zero, this]
        have e1 : (∫⁻ ω, ENNReal.ofReal (Real.exp (W s.toNNReal ω ^ 4)) ∂P)
            = ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 4)) ∂(gaussianReal 0 s.toNNReal) := by
          rw [← hlaw.map_eq, lintegral_map hfm (hWmeas _)]
        rw [e1, gaussianReal_of_var_ne_zero _ hv,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfm]
        have hs0 : 0 < s := hs.1
        set c : ℝ := (√(2 * Real.pi * s))⁻¹ with hc
        have hcpos : 0 < c := by positivity
        have hM : 0 < 1 / (2 * s) + 1 := by positivity
        have hle : (∫⁻ x in Set.Ici (1 / (2 * s) + 1), ENNReal.ofReal c) ≤
            ∫⁻ x, (gaussianPDF 0 s.toNNReal * fun x : ℝ => ENNReal.ofReal (Real.exp (x ^ 4))) x := by
          refine le_trans (setLIntegral_mono' measurableSet_Ici ?_) (setLIntegral_le_lintegral _ _)
          intro x hx
          simp only [Set.mem_Ici] at hx
          have hx2 : 1 / (2 * s) ≤ x ^ 2 := by
            have h1 : (0:ℝ) < 1 / (2 * s) := by positivity
            nlinarith
          have hexp : 0 ≤ x ^ 4 - x ^ 2 / (2 * s) := by
            have : x ^ 4 - x ^ 2 / (2 * s) = x ^ 2 * (x ^ 2 - 1 / (2 * s)) := by ring
            rw [this]
            exact mul_nonneg (sq_nonneg _) (by linarith)
          simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.coe_toNNReal _ hs0.le, mul_assoc, ← Real.exp_add]
          have : (1:ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * s) + x ^ 4) := by
            apply Real.one_le_exp
            have : -(x - 0) ^ 2 / (2 * s) + x ^ 4 = x ^ 4 - x ^ 2 / (2 * s) := by ring
            rw [this]; exact hexp
          nlinarith
        refine top_le_iff.mp (le_trans (le_of_eq ?_) hle)
        rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top]
        simpa using hcpos
      -- growthReturn
      have hjoint : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (W p.2.toNNReal p.1 ^ 4))) := by
        have h1 : StronglyMeasurable (Function.uncurry (fun (s : ℝ) (ω : Ω) => Real.exp (W s.toNNReal ω ^ 4))) :=
          stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hrc
            (fun s => (Real.measurable_exp.comp ((hWmeas _).pow_const 4)).stronglyMeasurable)
        exact ENNReal.measurable_ofReal.comp (h1.measurable.comp measurable_swap)
      have hret : (∫⁻ ω, ENNReal.ofReal (growthReturn W 1 ω) ∂P) = ⊤ := by
        have e1 : ∀ ω, ENNReal.ofReal (growthReturn W 1 ω) =
            ∫⁻ s in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (Real.exp (W s.toNNReal ω ^ 4)) := by
          intro ω
          unfold growthReturn
          rw [intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal]
          · exact ((hrc ω).intervalIntegrable 0 1).1
          · exact Filter.Eventually.of_forall (fun s => (Real.exp_pos _).le)
        simp_rw [e1]
        rw [lintegral_lintegral_swap hjoint.aemeasurable]
        rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => ⊤) hinf]
        simp
      have hnint : ¬Integrable (growthReturn W 1) P := by
        intro h
        exact absurd hret h.lintegral_lt_top.ne
      -- adaptedness of growthReturn
      have hadapt : ∀ s : ℝ, 0 ≤ s → StronglyMeasurable[F s.toNNReal] (growthReturn W s) := by
        intro s hs
        have hcont : ∀ ω, Continuous (fun u : ℝ => Real.exp (W (min u s).toNNReal ω ^ 4)) := fun ω =>
          (hrc ω).comp (continuous_id.min continuous_const)
        have h1 : @StronglyMeasurable (ℝ × Ω) ℝ _ (@Prod.instMeasurableSpace _ _ _ (F s.toNNReal))
            (Function.uncurry (fun (u : ℝ) (ω : Ω) => Real.exp (W (min u s).toNNReal ω ^ 4))) := by
          refine @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω ℝ ℝ _ _ _ _ _ _ _
            (F s.toNNReal) _ hcont ?_
          intro u
          have : StronglyMeasurable[F s.toNNReal] (W (min u s).toNNReal) :=
            (hWm _).mono (F.mono (Real.toNNReal_le_toNNReal (min_le_right _ _)))
          exact Real.continuous_exp.comp_stronglyMeasurable (this.pow 4)
        have h2 : StronglyMeasurable[F s.toNNReal] (fun ω => ∫ u in Set.Ioc (0:ℝ) s, Real.exp (W (min u s).toNNReal ω ^ 4)) := by
          let _ : MeasurableSpace Ω := F s.toNNReal
          exact StronglyMeasurable.integral_prod_left h1
        convert h2 using 1
        funext ω
        unfold growthReturn
        rw [intervalIntegral.integral_of_le hs]
        refine setIntegral_congr_fun measurableSet_Ioc ?_
        intro u hu
        simp only [min_eq_left hu.2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinf, hret, hnint, ?_⟩
      · -- Standing
        refine ⟨by simp [growthModel], by simp [growthModel], ?_⟩
        intro t ht x
        simp only [growthModel]
        exact ⟨continuousWithinAt_const, continuousWithinAt_const, continuousWithinAt_const,
          continuousWithinAt_const, continuousWithinAt_const⟩
      · intro t ht
        have := Real.continuous_exp.comp_stronglyMeasurable ((hWm t.toNNReal).pow 4)
        simp only [growthModel, growthState]
        exact ⟨this, this, stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const⟩
      · -- IsState
        have hW0 : ∀ᵐ ω ∂P, W 0 ω = 0 := hWb.toIsPreBrownianReal.eval_zero_ae_eq_zero
        have hcut : ∀ (u : ℝ≥0) (ω : Ω), cutoff growthModel.T (fun s ω => growthModel.ν s (growthState W s ω)) u ω
            = if (u : ℝ) ≤ 1 then 1 else 0 := by
          intro u ω
          simp [cutoff, growthModel]
        refine ⟨fun t ht => hWm _, ?_, fun u ω => W (min u 1) ω - W 0 ω, ⟨?_, ?_⟩, ?_⟩
        · refine Filter.Eventually.of_forall fun ω => ⟨?_, ?_, ?_⟩
          · exact ((hWcont ω).comp continuous_real_toNNReal).continuousOn
          · simp [growthModel]
          · simp [growthModel]
        · intro t ω
          simp_rw [hcut]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.2]
          refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
          · refine Measurable.aestronglyMeasurable ?_
            exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
              measurable_const measurable_const).pow_const 2
          · refine Filter.Eventually.of_forall fun u => ?_
            split_ifs <;> simp
        · intro t
          set N : ℕ → ℕ := fun n => min (2 ^ n) ⌊(2:ℝ) ^ n / (t : ℝ)⌋₊ with hN
          have hNle : ∀ n, N n ≤ 2 ^ n := fun n => min_le_left _ _
          set q : ℕ → ℝ := fun n => (N n : ℝ) * t / 2 ^ n with hq
          have ht0 : (0:ℝ) ≤ t := t.2
          have hqle : ∀ n, q n ≤ min (t:ℝ) 1 := by
            intro n
            have hp : (0:ℝ) < 2 ^ n := by positivity
            refine le_min ?_ ?_
            · have : (N n : ℝ) ≤ 2 ^ n := by exact_mod_cast hNle n
              simp only [hq]
              rw [div_le_iff₀ hp]
              nlinarith
            · have h1 : (N n : ℝ) ≤ (2:ℝ) ^ n / t := by
                refine le_trans ?_ (Nat.floor_le (by positivity))
                exact Nat.cast_le.mpr (min_le_right _ _)
              simp only [hq]
              rw [div_le_iff₀ hp, one_mul]
              rcases ht0.eq_or_lt with h | h
              · rw [← h]; simp
              · rwa [le_div_iff₀ h] at h1
          have hqlow : ∀ n, min (t:ℝ) 1 - t / 2 ^ n ≤ q n := by
            intro n
            have hp : (0:ℝ) < 2 ^ n := by positivity
            rcases ht0.eq_or_lt with h | h
            · simp [hq, ← h]
            · rcases le_total (2 ^ n) ⌊(2:ℝ) ^ n / (t : ℝ)⌋₊ with h2 | h2
              · have : N n = 2 ^ n := min_eq_left h2
                simp only [hq, this]
                push_cast
                rw [mul_div_cancel_left₀ _ hp.ne']
                have : 0 ≤ (t:ℝ) / 2 ^ n := by positivity
                linarith [min_le_left (t:ℝ) 1]
              · have : N n = ⌊(2:ℝ) ^ n / (t : ℝ)⌋₊ := min_eq_right h2
                have h3 := Nat.lt_floor_add_one ((2:ℝ) ^ n / (t : ℝ))
                rw [← this, div_lt_iff₀ h] at h3
                simp only [hq]
                have h4 : 1 < ((N n : ℝ) + 1) * t / 2 ^ n := by
                  rw [lt_div_iff₀ hp]; linarith
                have h5 : ((N n : ℝ) + 1) * t / 2 ^ n = (N n : ℝ) * t / 2 ^ n + t / 2 ^ n := by ring
                linarith [min_le_right (t:ℝ) 1]
          have hqlim : Tendsto q atTop (𝓝 (min (t:ℝ) 1)) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hqlow hqle
            have h1 : Tendsto (fun n : ℕ => (t:ℝ) / 2 ^ n) atTop (𝓝 0) := by
              have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (t:ℝ)
              simp only [mul_zero] at this
              refine this.congr fun n => ?_
              rw [div_pow, one_pow]; ring
            simpa using h1.const_sub (min (t:ℝ) 1)
          refine ⟨fun n k _ => if k < N n then 1 else 0, ?_, ?_, ?_, ?_⟩
          · intro n k hk
            exact measurable_const
          · intro n
            refine ⟨1, fun k hk ω => ?_⟩
            beta_reduce
            split_ifs <;> simp
          · -- L2 error
            have hstep : ∀ (n : ℕ) (u : ℝ) (ω : Ω), EthierKurtz.itoStepValue t n
                (fun k (_ : Ω) => if k < N n then (1:ℝ) else 0) u ω =
                if 0 < u ∧ u ≤ q n then 1 else 0 := by
              intro n u ω
              have hind : ∀ m : ℕ, (∑ k ∈ Finset.range m,
                  if (k : ℝ) * (t:ℝ) / (2 : ℝ) ^ n < u ∧ u ≤ ((k : ℝ) + 1) * (t:ℝ) / (2 : ℝ) ^ n
                    then (1:ℝ) else 0) = if 0 < u ∧ u ≤ (m:ℝ) * t / 2 ^ n then 1 else 0 := by
                intro m
                induction m with
                | zero =>
                  simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
                  rw [if_neg]
                  rintro ⟨h1, h2⟩; linarith
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih]
                  have h0 : 0 ≤ (m:ℝ) * t / 2 ^ n := by positivity
                  have h1 : (m:ℝ) * t / 2 ^ n ≤ ((m:ℝ) + 1) * t / 2 ^ n := by
                    gcongr; linarith
                  push_cast
                  generalize (m:ℝ) * t / 2 ^ n = x at *
                  generalize ((m:ℝ) + 1) * t / 2 ^ n = y at *
                  by_cases hu : 0 < u
                  · by_cases hx : u ≤ x
                    · rw [if_pos ⟨hu, hx⟩, if_neg (fun h => absurd h.1 (not_lt.mpr hx)),
                        if_pos ⟨hu, hx.trans h1⟩, add_zero]
                    · rw [if_neg (fun h => hx h.2), zero_add]
                      simp [hu, not_le.mp hx]
                  · rw [if_neg (fun h => hu h.1), if_neg (fun h => hu (lt_of_le_of_lt h0 h.1)),
                      if_neg (fun h => hu h.1), add_zero]
              rw [← hind (N n)]
              unfold EthierKurtz.itoStepValue
              rw [← Finset.sum_subset (Finset.range_mono (hNle n))]
              · refine Finset.sum_congr rfl fun k hk => ?_
                beta_reduce
                rw [if_pos (Finset.mem_range.mp hk)]
                rfl
              · intro k _ hk
                beta_reduce
                rw [if_neg (fun h => hk (Finset.mem_range.mpr h))]
                split_ifs <;> rfl
            simp_rw [hstep, hcut]
            refine tendstoInMeasure_of_tendsto_ae (fun n => aestronglyMeasurable_const) ?_
            refine Filter.Eventually.of_forall fun ω => ?_
            have hz : (0:ℝ) = ∫ u in (0:ℝ)..(t:ℝ), (0:ℝ) := by simp
            refine Tendsto.mono_right (y := 𝓝 (∫ u in (0:ℝ)..(t:ℝ), (0:ℝ))) ?_
              (le_of_eq (congrArg 𝓝 hz.symm))
            refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_ ?_ ?_
            · refine Filter.Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
              refine Measurable.pow_const (Measurable.sub ?_ ?_) 2
              · exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
                  (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const
              · exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
                  measurable_const measurable_const
            · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u _ => ?_
              split_ifs <;> simp
            · simp
            · have hne : ∀ᵐ u : ℝ ∂volume, u ≠ min (t:ℝ) 1 := by
                simp [ae_iff]
              filter_upwards [hne] with u hu hmem
              have hmem' : u ∈ Set.Ioc (0:ℝ) (t:ℝ) := (Set.uIoc_of_le ht0) ▸ hmem
              obtain ⟨hu0, hut⟩ := hmem'
              rw [Real.coe_toNNReal _ hu0.le]
              rcases lt_or_gt_of_ne hu with h | h
              · have hev : ∀ᶠ n in atTop, u < q n := hqlim.eventually (lt_mem_nhds h)
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [hev] with n hn
                rw [if_pos ⟨hu0, hn.le⟩, if_pos (h.le.trans (min_le_right _ _))]
                simp
              · refine tendsto_const_nhds.congr fun n => ?_
                rw [if_neg (fun h' => absurd (h'.2.trans (hqle n)) (not_le.mpr h)), if_neg]
                · simp
                · intro h1
                  exact absurd (le_min hut h1) (not_le.mpr h)
          · -- stochastic sums
            have hsum : ∀ (n : ℕ) (ω : Ω), EthierKurtz.itoStepSum W t n
                (fun k (_ : Ω) => if k < N n then (1:ℝ) else 0) ω =
                W (q n).toNNReal ω - W 0 ω := by
              intro n ω
              unfold EthierKurtz.itoStepSum
              rw [← Finset.sum_subset (Finset.range_mono (hNle n))]
              · have h1 : ∀ k ∈ Finset.range (N n), (if k < N n then (1:ℝ) else 0) *
                  (W (((k : ℝ≥0) + 1) * t / (2 : ℝ≥0) ^ n) ω - W ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω)
                  = (fun j : ℕ => W ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω) (k+1) -
                    (fun j : ℕ => W ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω) k := by
                  intro k hk
                  rw [if_pos (Finset.mem_range.mp hk), one_mul]
                  simp
                refine (Finset.sum_congr rfl h1).trans ?_
                refine (Finset.sum_range_sub (fun j : ℕ => W ((j : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω) (N n)).trans ?_
                have h2 : (q n).toNNReal = (N n : ℝ≥0) * t / 2 ^ n := by
                  apply NNReal.eq
                  rw [Real.coe_toNNReal _ (by positivity)]
                  simp [hq]
                simp [h2]
              · intro k _ hk
                beta_reduce
                rw [if_neg (fun h => hk (Finset.mem_range.mpr h))]
                simp
            refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
            · have : EthierKurtz.itoStepSum W t n
                (fun k (_ : Ω) => if k < N n then (1:ℝ) else 0) = fun ω => W (q n).toNNReal ω - W 0 ω :=
                funext (hsum n)
              rw [this]
              exact ((hWmeas _).sub (hWmeas _)).aestronglyMeasurable
            · refine Filter.Eventually.of_forall fun ω => ?_
              simp_rw [hsum]
              have h1 : Tendsto (fun n => (q n).toNNReal) atTop (𝓝 (min t 1)) := by
                have := (continuous_real_toNNReal.tendsto _).comp hqlim
                have h2 : (min (t:ℝ) 1).toNNReal = min t 1 := by
                  apply NNReal.eq
                  rw [Real.coe_toNNReal _ (by positivity)]
                  simp
                rw [h2] at this
                exact this
              exact (((hWcont ω).tendsto _).comp h1).sub_const _
        · intro t ht
          have ht1 : t ≤ 1 := ht.2
          filter_upwards [hW0] with ω hω
          have : min t.toNNReal 1 = t.toNNReal := min_eq_left (by simpa using ht1)
          simp only [growthState, growthModel, this, hω]
          simp [hω]
      · -- IsReturn
        have hdrift : ∀ (s : ℝ) (ω : Ω), drift growthModel (fun _ _ _ => 0) (growthState W) (growthReturn W) s ω
            = Real.exp (W s.toNNReal ω ^ 4) := by
          intro s ω
          simp [drift, growthModel, growthState]
        have hcut : ∀ (u : ℝ≥0) (ω : Ω), cutoff (growthModel.T - 0) (fun u ω => growthModel.σ (0+u) (growthState W (0+u) ω) *
            (fun _ _ _ => (0:ℝ)) (0+u) (growthReturn W (0+u) ω) (growthState W (0+u) ω)) u ω = 0 := by
          intro u ω
          simp [cutoff]
        refine ⟨fun s hs => hadapt s hs.1, ?_, fun _ _ => 0, ⟨?_, ?_⟩, ?_⟩
        · refine Filter.Eventually.of_forall fun ω => ⟨?_, ?_, ?_⟩
          · exact (intervalIntegral.continuous_primitive
              (fun a b => (hrc ω).intervalIntegrable a b) 0).continuousOn
          · simp_rw [hdrift]
            exact (hrc ω).intervalIntegrable _ _
          · simp
        · intro t ω
          simp_rw [hcut]
          simp
        · intro t
          refine ⟨fun _ _ _ => 0, fun n k hk => measurable_const, fun n => ⟨0, by simp⟩, ?_, ?_⟩
          · have hz0 : ∀ (n : ℕ) (u : ℝ) (ω : Ω),
                EthierKurtz.itoStepValue t n (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) u ω = 0 := by
              intro n u ω
              unfold EthierKurtz.itoStepValue
              refine Finset.sum_eq_zero fun k _ => ?_
              split_ifs <;> rfl
            simp_rw [hcut]
            refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
            · beta_reduce
              simp_rw [hz0]
              exact aestronglyMeasurable_const
            · beta_reduce
              simp_rw [hz0]
              simp
          · refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
            · have : EthierKurtz.itoStepSum (shifted B 0) t n (fun _ _ => 0) = fun _ => (0:ℝ) := by
                funext ω; simp [EthierKurtz.itoStepSum]
              rw [this]
              exact aestronglyMeasurable_const
            · simp [EthierKurtz.itoStepSum]
        · intro s hs
          refine Filter.Eventually.of_forall fun ω => ?_
          simp_rw [hdrift]
          simp [growthReturn]
      · -- PrintedAdmissible
        simp only [PrintedAdmissible]
        simp [lowerCE]
      · simp [growthModel]
      · rw [hexpfun]; exact integrable_const _
      · simp [hexpfun]
      · intro h
        exact hnint (h.integrable one_le_two)
