-- Prove2me | solution 1 for RegretMatching.Main.step_M10
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:00.010463+00:00
-- url     : https://prove2.me/submissions/186bf6a0-368d-43d0-872b-edc39a8a7571

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_4b.hex_5c.Thm_RegretMatching_Main_step_M9

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory MeasureTheory ENNReal NNReal


open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

/-- A nonnegative adapted process with summable deterministic errors in its
one-step supermartingale bound converges almost surely to zero if its means do. -/
private lemma ae_tendsto_zero_of_summable_condExp_error
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {X : ℕ → Ω → ℝ} {e : ℕ → ℝ}
    (hadapt : Adapted ℱ X) (hint : ∀ n, Integrable (X n) μ)
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    (he : ∀ n, 0 ≤ e n) (hsum : Summable e)
    (hstep : ∀ n, ∀ᵐ ω ∂μ, (μ[X (n + 1) | ℱ n]) ω ≤ X n ω + e n)
    (hmean : Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  let tail (n : ℕ) := (∑' k, e k) - ∑ k ∈ Finset.range n, e k
  have htail_nonneg (n : ℕ) : 0 ≤ tail n :=
    sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range n) (fun k _ => he k))
  have htail_step (n : ℕ) : e n + tail (n + 1) = tail n := by
    simp only [tail, Finset.sum_range_succ]
    abel
  have htail : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail, sub_self] using
      (tendsto_const_nhds (x := ∑' k, e k)).sub hsum.hasSum.tendsto_sum_nat

  let Y (n : ℕ) (ω : Ω) := X n ω + tail n
  have hYint (n : ℕ) : Integrable (Y n) μ := (hint n).add (integrable_const (tail n))
  have hY : Supermartingale Y ℱ μ := by
    have hYadapt : StronglyAdapted ℱ Y :=
      fun n => (hadapt n).stronglyMeasurable.add stronglyMeasurable_const
    apply supermartingale_nat hYadapt hYint
    intro n
    have hadd := condExp_add (hint (n + 1)) (integrable_const (μ := μ) (tail (n + 1))) (ℱ n)
    rw [condExp_const (ℱ.le n)] at hadd
    filter_upwards [hadd, hstep n] with ω hω hle
    change (μ[Y (n + 1) | ℱ n]) ω ≤ X n ω + tail n
    calc
      _ = (μ[X (n + 1) | ℱ n]) ω + tail (n + 1) := hω
      _ ≤ (X n ω + e n) + tail (n + 1) := add_le_add hle le_rfl
      _ = X n ω + tail n := by rw [add_assoc, htail_step]

  -- Nonnegativity identifies the L¹ norm of the negated process with the mean of Y.
  have hnorm (n : ℕ) : eLpNorm ((-Y) n) 1 μ = ENNReal.ofReal (∫ ω, Y n ω ∂μ) := by
    change eLpNorm (-(Y n)) 1 μ = _
    rw [eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hYint n)]
    apply congrArg ENNReal.ofReal
    apply integral_congr_ae
    filter_upwards [hnonneg n] with ω hω
    exact Real.norm_of_nonneg (add_nonneg hω (htail_nonneg n))
  let R : ℝ≥0 := Real.toNNReal (∫ ω, Y 0 ω ∂μ)
  have hbdd (n : ℕ) : eLpNorm ((-Y) n) 1 μ ≤ (R : ℝ≥0∞) := by
    rw [hnorm]
    change ENNReal.ofReal (∫ ω, Y n ω ∂μ) ≤ ENNReal.ofReal (∫ ω, Y 0 ω ∂μ)
    apply ENNReal.ofReal_le_ofReal
    simpa only [Measure.restrict_univ] using
      (hY.setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ)
  have hYmean : Tendsto (fun n => ∫ ω, Y n ω ∂μ) atTop (𝓝 0) := by
    have hcalc (n : ℕ) : (∫ ω, Y n ω ∂μ) = (∫ ω, X n ω ∂μ) + μ.real Set.univ * tail n := by
      simp only [Y, integral_add (hint n) (integrable_const (μ := μ) (tail n)),
        integral_const, smul_eq_mul]
    simpa only [hcalc, mul_zero, add_zero] using
      hmean.add ((tendsto_const_nhds (x := μ.real Set.univ)).mul htail)
  have hnorm_lim : Tendsto (fun n => eLpNorm ((-Y) n) 1 μ) atTop (𝓝 0) := by
    simpa only [hnorm, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hYmean

  let g := ℱ.limitProcess (-Y) μ
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (-Y) n ω) atTop (𝓝 (g ω)) :=
    hY.neg.ae_tendsto_limitProcess hbdd
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1)
    (fun n => (hY.neg.integrable n).aestronglyMeasurable) g hlim
  have hg : g =ᵐ[μ] 0 := by
    apply (eLpNorm_eq_zero_iff (hY.neg.memLp_limitProcess hbdd).1 one_ne_zero).mp
    exact le_antisymm (hfatou.trans_eq hnorm_lim.liminf_eq) (by positivity)
  filter_upwards [hlim, hg] with ω hω hzero
  change g ω = 0 at hzero
  rw [hzero] at hω
  simpa only [Pi.neg_apply, neg_neg, Y, add_sub_cancel_right, neg_zero, sub_zero] using
    hω.neg.sub htail


open MeasureTheory ProbabilityTheory Filter

namespace RegretMatching.Main.M9Bridge

variable {ι : Type} {S : ι → Type} {Ω : Type} [m : MeasurableSpace Ω]

/-- The only part of `IsPlay` needed to construct the filtration is `hplay.1`. -/
abbrev PlayMeasurable (play : ℕ → Ω → (∀ j, S j)) : Prop :=
  ∀ t a, MeasurableSet {ω | play t ω = a}

private theorem tSeq_mono : Monotone tSeq := by
  intro a b hab
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hab) (by norm_num)

noncomputable def weight (n : ℕ) : ℝ := (tSeq (n + 1) : ℝ) ^ 2

noncomputable def error (C : ℝ) (n : ℕ) : ℝ := |C| * (n + 1 : ℝ) ^ 2 / weight (n + 1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  have h : 1 ≤ tSeq (n + 1) := by
    calc
      1 = tSeq 1 := by simp [tSeq]
      _ ≤ tSeq (n + 1) := tSeq_mono (by omega)
  have hp : 0 < (tSeq (n + 1) : ℝ) := by exact_mod_cast (show 0 < tSeq (n + 1) by omega)
  exact pow_pos hp 2

private theorem weight_le_succ (n : ℕ) : weight n ≤ weight (n + 1) := by
  have h : tSeq (n + 1) ≤ tSeq (n + 1 + 1) := tSeq_mono (Nat.le_succ _)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2

/-- The discrete sigma algebra pulled back along the length-`t` history. -/
def historySpace (play : ℕ → Ω → (∀ j, S j)) (t : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (hist play t) ⊤

private theorem historySpace_mono (play : ℕ → Ω → (∀ j, S j)) : Monotone (historySpace play) := by
  intro a b hab
  letI : MeasurableSpace (Fin a → (∀ j, S j)) := ⊤
  letI : MeasurableSpace (Fin b → (∀ j, S j)) := ⊤
  let cutHistory (h : Fin b → (∀ j, S j)) : Fin a → (∀ j, S j) := fun k => h (Fin.castLE hab k)
  exact MeasurableSpace.comap_le_comap_of_eq_comp cutHistory measurable_from_top rfl

variable [Fintype ι] [∀ j, Fintype (S j)]

private theorem historySpace_le {play : ℕ → Ω → (∀ j, S j)} (hm : PlayMeasurable play) (t : ℕ) :
    historySpace play t ≤ m := by
  letI : MeasurableSpace (Fin t → (∀ j, S j)) := ⊤
  unfold historySpace
  apply Measurable.comap_le
  apply measurable_to_countable'
  intro h
  have heq : (hist play t) ⁻¹' {h} = ⋂ k : Fin t, {ω | play k ω = h k} := by
    ext ω
    rw [Set.mem_iInter]
    exact ⟨fun e k => congrFun e k, fun e => funext e⟩
  rw [heq]
  exact MeasurableSet.iInter fun k => hm k (h k)

noncomputable def filtration {play : ℕ → Ω → (∀ j, S j)} (hm : PlayMeasurable play) : Filtration ℕ m where
  seq n := historySpace play (tSeq (n + 1))
  mono' := fun _ _ h => historySpace_mono play (tSeq_mono (Nat.add_le_add_right h 1))
  le' := fun n => historySpace_le hm (tSeq (n + 1))

private theorem ae_history_mass_ne_zero (P : Measure Ω) (play : ℕ → Ω → (∀ j, S j)) (t : ℕ) :
    ∀ᵐ ω ∂P, P {z | hist play t z = hist play t ω} ≠ 0 := by
  have avoid (h : Fin t → (∀ j, S j)) : ∀ᵐ ω ∂P,
      P {z | hist play t z = h} = 0 → hist play t ω ≠ h := by
    by_cases hz : P {z | hist play t z = h} = 0
    · exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun _ hω _ => hω
    · exact ae_of_all _ fun _ h0 => (hz h0).elim
  filter_upwards [ae_all_iff.mpr avoid] with ω hω
  exact fun hz => hω (hist play t ω) hz rfl

/-- On a positive-mass fiber the ordinary conditional expectation equals the public
history expectation. Simultaneously discarding all null fibers gives the a.e. identity. -/
theorem condExp_eq_hist {P : Measure Ω} [IsFiniteMeasure P] {play : ℕ → Ω → (∀ j, S j)}
    (hm : PlayMeasurable play) (t : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | historySpace play t] =ᵐ[P] fun ω => condExpHist P play (hist play t ω) f := by
  letI : MeasurableSpace (Fin t → (∀ j, S j)) := ⊤
  filter_upwards [ae_history_mass_ne_zero P play t] with ω hn
  let s : Set Ω := {z | hist play t z = hist play t ω}
  have hs : MeasurableSet[historySpace play t] s := ⟨{hist play t ω}, trivial, rfl⟩
  have hle := historySpace_le hm t
  have hr : (P s).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top P s⟩
  let g := P[f | historySpace play t]
  have hg : StronglyMeasurable[(⊤ : MeasurableSpace (Fin t → (∀ j, S j))).comap (hist play t)] g :=
    stronglyMeasurable_condExp
  have hconst : (∫ z in s, g z ∂P) = (P s).toReal * g ω := by
    calc
      _ = ∫ _ in s, g ω ∂P := setIntegral_congr_fun (hle s hs) fun _ hz => hg.factorsThrough hz
      _ = _ := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hmass : (∫ z in s, f z ∂P) = (P s).toReal * g ω :=
    (setIntegral_condExp hle hf hs).symm.trans hconst
  change g ω = ∫ z, f z ∂((P s)⁻¹ • P.restrict s)
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hmass, inv_mul_cancel_left₀ hr]

variable [DecidableEq ι] [∀ j, DecidableEq (S j)]

noncomputable def X (u : ι → (∀ j, S j) → ℝ) (i : ι) (play : ℕ → Ω → (∀ j, S j))
    (n : ℕ) (ω : Ω) : ℝ := rho u i (hist play (tSeq (n + 1)) ω)

variable {u : ι → (∀ j, S j) → ℝ} {i : ι} {play : ℕ → Ω → (∀ j, S j)}

theorem adapted_X (hm : PlayMeasurable play) : Adapted (filtration hm) (X u i play) := by
  intro n
  let t := tSeq (n + 1)
  have hg : Measurable[⊤] (rho u i (t := t)) := measurable_from_top
  exact hg.comp (comap_measurable (hist play t))

theorem nonneg_X (n : ℕ) (ω : Ω) : 0 ≤ X u i play n ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integrable_X {P : Measure Ω} [IsFiniteMeasure P] (hm : PlayMeasurable play) (n : ℕ) :
    Integrable (X u i play n) P := by
  classical
  let t := tSeq (n + 1)
  have hmX := (adapted_X (u := u) (i := i) hm n).mono ((filtration hm).le n) le_rfl
  apply Integrable.of_bound hmX.aestronglyMeasurable (∑ h : Fin t → (∀ j, S j), ‖rho u i h‖)
  exact ae_of_all _ fun ω => Finset.single_le_sum (f := fun h => ‖rho u i h‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (hist play t ω))

/-- For `⟨C, hC⟩` from `step_M9`, supply `hC p₁ hp₁ Ω P play hplay` as this argument. -/
def HistoryBound (u : ι → (∀ j, S j) → ℝ) (i : ι) (P : Measure Ω)
    (play : ℕ → Ω → (∀ j, S j)) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ h : Fin (tSeq n) → (∀ j, S j), P {ω | hist play (tSeq n) ω = h} ≠ 0 →
    condExpHist P play h (fun ω => (tSeq (n + 1) : ℝ) ^ 2 * rho u i (hist play (tSeq (n + 1)) ω))
      ≤ (tSeq n : ℝ) ^ 2 * rho u i h + C * (n : ℝ) ^ 2

variable {P : Measure Ω} [IsProbabilityMeasure P] {C : ℝ}

theorem weighted_conditional (hm : PlayMeasurable play) (h9 : HistoryBound u i P play C) (n : ℕ) :
    ∀ᵐ ω ∂P, weight (n + 1) * (P[X u i play (n + 1) | filtration hm n]) ω ≤
      weight n * X u i play n ω + C * (n + 1 : ℝ) ^ 2 := by
  let t := tSeq (n + 1)
  let f := X u i play (n + 1)
  have hce := condExp_eq_hist hm t (integrable_X (P := P) (u := u) (i := i) hm (n + 1))
  filter_upwards [hce, ae_history_mass_ne_zero P play t] with ω he hp
  have h := h9 (n + 1) (by omega) (hist play t ω) hp
  change (∫ z, weight (n + 1) * f z ∂P[|{z | hist play t z = hist play t ω}]) ≤ _ at h
  rw [integral_const_mul] at h
  change weight (n + 1) * (P[f | historySpace play t]) ω ≤ _
  rw [show (P[f | historySpace play t]) ω = condExpHist P play (hist play t ω) f from he]
  simpa only [weight, X, t, f, condExpHist, Nat.cast_add, Nat.cast_one] using h

theorem normalized_conditional (hm : PlayMeasurable play) (h9 : HistoryBound u i P play C) (n : ℕ) :
    ∀ᵐ ω ∂P, (P[X u i play (n + 1) | filtration hm n]) ω ≤ X u i play n ω + error C n := by
  filter_upwards [weighted_conditional hm h9 n] with ω hω
  have hweight := mul_le_mul_of_nonneg_right (weight_le_succ n) (nonneg_X (u := u) (i := i) (play := play) n ω)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg (n + 1 : ℝ))
  have hp := weight_pos (n + 1)
  unfold error
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [hω, hweight, hC]

theorem weighted_integrated (hm : PlayMeasurable play) (h9 : HistoryBound u i P play C) (n : ℕ) :
    weight (n + 1) * (∫ ω, X u i play (n + 1) ω ∂P) ≤
      weight n * (∫ ω, X u i play n ω ∂P) + C * (n + 1 : ℝ) ^ 2 := by
  have hX := integrable_X (P := P) (u := u) (i := i) hm n
  have h := integral_mono_ae (integrable_condExp.const_mul (weight (n + 1)))
    ((hX.const_mul (weight n)).add (integrable_const (C * (n + 1 : ℝ) ^ 2)))
    (weighted_conditional hm h9 n)
  simpa only [Pi.add_apply, integral_add (hX.const_mul (weight n)) (integrable_const _), integral_const_mul,
    integral_condExp ((filtration hm).le n), integral_const, probReal_univ, one_smul] using h

theorem normalized_integrated (hm : PlayMeasurable play) (h9 : HistoryBound u i P play C) (n : ℕ) :
    (∫ ω, X u i play (n + 1) ω ∂P) ≤ (∫ ω, X u i play n ω ∂P) + error C n := by
  have hX := integrable_X (P := P) (u := u) (i := i) hm n
  have h := integral_mono_ae integrable_condExp (hX.add (integrable_const (error C n)))
    (normalized_conditional hm h9 n)
  simpa only [Pi.add_apply, integral_add hX (integrable_const _), integral_condExp ((filtration hm).le n),
    integral_const, probReal_univ, one_smul] using h

end RegretMatching.Main.M9Bridge

namespace RegretMatching.Main.M9Bridge

private lemma decay (k n : ℕ) :
    ((n : ℝ)+1)^k / weight n ≤ 4 * ((n : ℝ)+1)^((k : ℝ)-10/3) := by
  let x := (n : ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hfloor : x^(5/3 : ℝ) < (tSeq (n+1) : ℝ)+1 := by
    simpa only [x, tSeq, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (((n+1 : ℕ) : ℝ)^(5/3 : ℝ)))
  have hone : 1 ≤ tSeq (n+1) := (Nat.one_le_floor_iff _).2
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n+1 by omega)) (by norm_num))
  have hle : x^(5/3 : ℝ) ≤ 2 * (tSeq (n+1) : ℝ) := by
    have : (1 : ℝ) ≤ tSeq (n+1) := by exact_mod_cast hone
    linarith
  have hw : x^(10/3 : ℝ) ≤ 4 * weight n := calc
    _ = (x^(5/3 : ℝ))^2 := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
    _ ≤ (2*(tSeq (n+1) : ℝ))^2 := by gcongr
    _ = _ := by unfold weight; ring
  change x^k / weight n ≤ 4 * x^((k : ℝ)-10/3)
  apply (div_le_iff₀ (weight_pos n)).2
  calc
    x^k = x^((k : ℝ)-10/3) * x^(10/3 : ℝ) := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_natCast]
    _ ≤ x^((k : ℝ)-10/3) * (4 * weight n) := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hx.le _)
    _ = _ := by ring

private lemma errors_summable (C : ℝ) : Summable (error C) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)+1)^(-(4/3) : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^(-(4/3) : ℝ)) 1).2
      (Real.summable_nat_rpow.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (weight_pos _).le) _ (hs.mul_left (4*|C|))
  intro n
  have h := decay 2 n
  norm_num only [Nat.cast_ofNat, show (2:ℝ)-10/3 = -(4/3) by norm_num] at h
  calc
    error C n = |C| * (((n : ℝ)+1)^2 / weight (n+1)) := by unfold error; ring
    _ ≤ |C| * (((n : ℝ)+1)^2 / weight n) := by gcongr <;> first | exact weight_pos _ | exact weight_le_succ _
    _ ≤ |C| * (4*((n : ℝ)+1)^(-(4/3) : ℝ)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

private lemma means_zero {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, weight (n+1) * a (n+1) ≤ weight n * a n + C * ((n:ℝ)+1)^2) :
    Tendsto a atTop (𝓝 0) := by
  let A := |weight 0 * a 0| + |C|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : C ≤ A := by dsimp [A]; linarith only [le_abs_self C, abs_nonneg (weight 0 * a 0)]
  have hbound (n : ℕ) : weight n * a n ≤ A * ((n : ℝ)+1)^3 := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_add, one_pow, mul_one]; dsimp [A]; linarith only [le_abs_self (weight 0 * a 0), abs_nonneg C]
    | succ n ih =>
      push_cast
      apply (hstep n).trans
      apply (add_le_add ih (mul_le_mul_of_nonneg_right hC (sq_nonneg _))).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hA
      nlinarith only [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hub (n : ℕ) : a n ≤ (A*4) * ((n : ℝ)+1)^(-(1/3) : ℝ) := calc
    _ ≤ (A * ((n : ℝ)+1)^3) / weight n := (le_div_iff₀ (weight_pos n)).2 (by simpa only [mul_comm (a n)] using hbound n)
    _ = A * (((n : ℝ)+1)^3 / weight n) := by ring
    _ ≤ A * (4 * ((n : ℝ)+1)^((3:ℝ)-10/3)) := mul_le_mul_of_nonneg_left (decay 3 n) hA
    _ = _ := by norm_num1; ring
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hd := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3 : ℝ))).comp ht
  apply squeeze_zero ha hub
  simpa using (tendsto_const_nhds (x := A*4)).mul hd

end RegretMatching.Main.M9Bridge

open RegretMatching.Main RegretMatching.Main.M9Bridge

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (p₁ : ∀ i, S i → ℝ) (hp₁ : ∀ i, p₁ i ∈ stdSimplex ℝ (S i))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (play : ℕ → Ω → (∀ i, S i)) (hplay : IsPlay (rmMixed u μ p₁) P play)
    (i : ι) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => rho u i (hist play (tSeq (n + 1)) ω)) atTop (𝓝 0) := by
  classical
  obtain ⟨C, h9⟩ := step_M9 u M hM μ hμ i
  have hm : PlayMeasurable play := hplay.1
  have hb : HistoryBound u i P play C := h9 p₁ hp₁ Ω P play hplay
  apply ae_tendsto_zero_of_summable_condExp_error (adapted_X (u := u) (i := i) hm)
    (integrable_X hm) (fun n => ae_of_all _ (nonneg_X n)) (e := error C)
  · intro n; exact div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (weight_pos _).le
  · exact errors_summable C
  · exact normalized_conditional hm hb
  · exact means_zero (fun n => integral_nonneg (nonneg_X n)) (weighted_integrated hm hb)
