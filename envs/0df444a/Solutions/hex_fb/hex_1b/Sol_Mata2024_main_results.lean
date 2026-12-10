-- Prove2me | solution 1 for Mata2024.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T14:57:26.80196+00:00
-- url     : https://prove2.me/submissions/31215342-e786-4308-b01d-aa4ece15a6b9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_49.hex_cb.Thm_Mata2024_reflection_exists
import Theorems.hex_41.hex_e3.Thm_Mata2024_clock_reduction
import Theorems.hex_a9.hex_0b.Thm_Mata2024_payoff_slopes
import Theorems.hex_79.hex_22.Thm_Mata2024_lemma2_1
import Theorems.hex_29.hex_f2.Thm_Mata2024_barrier_comparison
import Theorems.hex_b2.hex_46.Thm_Mata2024_reserve_comparison
import Theorems.hex_bf.hex_11.Thm_Mata2024_lemma2_2
import Theorems.hex_df.hex_e8.Thm_Mata2024_lemma2_3
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_63.hex_80.Thm_Mata2024_zero_candidate_criterion
import Theorems.hex_65.hex_3e.Thm_Mata2024_barrier_cash_derivatives
import Theorems.hex_46.hex_2c.Thm_Mata2024_barrier_terminal_derivative
import Theorems.hex_7c.hex_68.Thm_Mata2024_zero_barrier_limit
import Theorems.hex_11.hex_76.Thm_Mata2024_lemma2_4
import Theorems.hex_b8.hex_f3.Thm_Mata2024_lemma3_1
import Theorems.hex_94.hex_fd.Thm_Mata2024_remark3_1
import Theorems.hex_03.hex_f4.Thm_Mata2024_verification_finite
import Theorems.hex_5e.hex_bd.Thm_Mata2024_lemma3_2
import Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
import Theorems.hex_5d.hex_b6.Thm_Mata2024_lemma3_4
import Theorems.hex_7d.hex_24.Thm_Mata2024_lemma3_5
import Theorems.hex_f4.hex_2f.Thm_Mata2024_lemma3_6
import Theorems.hex_d0.hex_b7.Thm_Mata2024_lemma3_7
import Theorems.hex_69.hex_ef.Thm_Mata2024_lemma3_8
import Theorems.hex_15.hex_d4.Thm_Mata2024_theorem3_1
import Theorems.hex_d7.hex_39.Thm_Mata2024_map_reflection
import Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Theorems.hex_4d.hex_a9.Thm_Mata2024_proposition4_1
import Theorems.hex_92.hex_48.Thm_Mata2024_proposition4_2
import Theorems.hex_96.hex_0e.Thm_Mata2024_corollary4_1
import Theorems.hex_f8.hex_65.Thm_Mata2024_proposition4_3
import Theorems.hex_05.hex_73.Thm_Mata2024_remark4_5
import Theorems.hex_30.hex_03.Thm_Mata2024_gamma_contraction
import Theorems.hex_a9.hex_42.Thm_Mata2024_lemma4_1
import Theorems.hex_4b.hex_7d.Thm_Mata2024_lemma4_2
import Theorems.hex_34.hex_48.Thm_Mata2024_proposition4_4
import Theorems.hex_27.hex_8a.Thm_Mata2024_theorem4_1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution :
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x : ℝ) (hb : Eligible M b),
    (IsBarrier M b x (barrier M b x) ∧
    ∀ π : Policy Ω, IsBarrier M b x π →
      ∀ᵐ ω ∂P, ∀ t, π.L t ω = (barrier M b x).L t ω ∧
        π.R t ω = (barrier M b x).R t ω)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (x : ℝ) (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : Ω → ℝ≥0) (hT : IsClock M r T),
    (stoppedNPV P q π.L T = dividendNPV P (q+r) π ∧
    stoppedNPV P q π.R T = injectionNPV P (q+r) π ∧
    stoppedReward M q x π w T = (r : EReal)*terminalReward M (q+r) x π w)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β),
    (let l := fun y => β*(q+r)-r*rightSlope w y;
    AntitoneOn (rightSlope w) (Ici 0) ∧ MonotoneOn l (Ici 0) ∧
    (∀ y ≥ 0, 0 ≤ l y ∧ l y ≤ β*(q+r)) ∧
    ∃ a : ℝ, (β-1)*(q+r) < a ∧ Tendsto l atTop (𝓝 a))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : Eligible M b),
    (let π := barrier M b x;
    Admissible M (q+r) x π ∧ dividendNPV P (q+r) π < ⊤ ∧
    injectionNPV P (q+r) π < ⊤ ∧
    terminalValue M q r β x w π = (barrierValue M q r β b x w : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b c x : ℝ) (hb : Eligible M b) (hbc : b < c),
    (let π := barrier M b x;
    let ρ := barrier M c x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω-ρ.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      ∀ t, reserve M x ρ t ω-reserve M x π t ω ∈ Icc 0 (c-b))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x ε : ℝ) (hb : 0 < b) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ b),
    (let π := barrier M b x;
    let ρ := barrier M b (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω-π.L t ω) ∧ Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      Antitone (fun t => reserve M (x+ε) ρ t ω-reserve M x π t ω) ∧
      ∀ t, reserve M (x+ε) ρ t ω-reserve M x π t ω ∈ Icc 0 ε ∧
        ρ.L t ω-π.L t ω ∈ Icc 0 ε ∧ π.R t ω-ρ.R t ω ∈ Icc 0 ε)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β),
    (AntitoneOn (g M (q+r) r β w) (Ici 0) ∧
    ∃ l : ℝ, 0 ≤ l ∧ l < (q+r)/r ∧ Tendsto (rightSlope w) atTop (𝓝 l) ∧
      Tendsto (g M (q+r) r β w) atTop (𝓝 (r/(q+r)*l)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β),
    ((∀ b ≥ 0, ContinuousWithinAt (g M (q+r) r β w) (Ici b) b) ∧
    (downRegular M → ContinuousOn (g M (q+r) r β w) (Ici 0)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β),
    (let b := candidate M (q+r) r β w;
    ({a : ℝ | 0 ≤ a ∧ g M (q+r) r β w a < 1}).Nonempty ∧
    0 ≤ b ∧ Eligible M b ∧
    (∀ a ≥ 0, a < b → 1 ≤ g M (q+r) r β w a) ∧
    (∀ a ≥ b, g M (q+r) r β w a ≤ 1) ∧
    (downRegular M → 0 < b ∧ g M (q+r) r β w b = 1) ∧
    (b = 0 → BV M ∧ 0 ≤ adjustedDrift M ∧ M.ν (Iio 0) < ⊤))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hbv : BV M) (hd : 0 ≤ adjustedDrift M) (hf : M.ν (Iio 0) < ⊤),
    (let intensity := (M.ν (Iio 0)).toReal;
    g M (q+r) r β w 0 = (β*intensity+r*rightSlope w 0)/(q+r+intensity) ∧
    (candidate M (q+r) r β w = 0 → intensity*(β-1)-(q+r)+r*rightSlope w 0 ≤ 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (α b x : ℝ) (hα : 0 < α) (hb : 0 < b),
    (let den := 1 - nu M α b * nuX M α 0 b;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M α x (b+ε)-VL M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b/den)) ∧
    Tendsto (fun ε : ℝ => (VR M α x (b+ε)-VR M α x b)/ε) (𝓝[>] 0) (𝓝 (-nuX M α x b*nu M α b/den)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : 0 < b),
    (let α := q+r;
    let A := fun a => fullOccupation M α x (barrier M a x) w;
    let den := 1 - nu M α b * nuX M α 0 b;
    Tendsto (fun ε : ℝ => (A (b+ε)-A b)/ε) (𝓝[>] 0)
      (𝓝 (nuX M α x b * Hres M α b (rightSlope w) b / den)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hbv : BV M) (x : ℝ),
    (Tendsto (fun b => barrierValue M q r β b x w) (𝓝[>] 0)
      (𝓝 (barrierValue M q r β 0 x w)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β),
    (∀ x b : ℝ, Eligible M b → barrierValue M q r β b x w ≤ barrierValue M q r β (candidate M (q+r) r β w) x w)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hf : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤),
    (ResolventRegular M)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hreg : ResolventRegular M) (hbv : ¬ BV M) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b),
    (let h := fun x => ∫ ω, disc θ (strictBelow (upper M b x) 0 ω) ∂P;
    (∀ x, Hres M θ b (fun _ => 1) x = (1-h x)/θ) ∧
    ∃ d : ℝ → ℝ, DensityOn h d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 b), ContinuousWithinAt d (Ioc 0 b) x)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : ℝ≥0),
    (let α := q+r;
    let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    let Wp := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P;
    let Wn := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (-(Real.exp (-α*t)*w (reserve M x π t.toNNReal ω))) ∂volume ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + (r : EReal)*((Wp : EReal)-(Wn : EReal)) +
      ((Real.exp (-α*(T : ℝ))*f 0 : ℝ) : EReal) ≤ (f x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0),
    (∀ x : ℝ, terminalOpt M q r β x w ≤ (f x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b : ℝ) (hb : Eligible M b),
    (let f := fun x => barrierValue M q r β b x w;
    Continuous f ∧
    (∀ x < 0, HasDerivAt f β x) ∧ (∀ x > b, HasDerivAt f 1 x) ∧
    (∀ x ∈ Ioo 0 b, HasDerivAt f
      (phiUp M (q+r) b x+β*phiDown M (q+r) b x+r*exitOccupation M (q+r) b x (rightSlope w)) x ∧
      exitOccupation M (q+r) b x (rightSlope w) = exitOccupation M (q+r) b x (leftSlope w)) ∧
    ContinuousOn (deriv f) (Ioo 0 b))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) (hb : 0 < candidate M (q+r) r β w),
    (∃ p ∈ Icc (0 : ℝ) 1, mixedG M (q+r) r β (candidate M (q+r) r β w) p w (candidate M (q+r) r β w) = 1)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M),
    (let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    Continuous f ∧ ContinuousOn (deriv f) (Ioi 0) ∧
    (∀ x < 0, HasDerivAt f β x) ∧
    (b = 0 → ∀ x > 0, HasDerivAt f 1 x) ∧
    (0 < b → ∃ p ∈ Icc (0 : ℝ) 1,
      mixedG M (q+r) r β b p w b = 1 ∧
      ∀ x ≠ 0, HasDerivAt f (mixedG M (q+r) r β b p w x) x))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M),
    (let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ConcaveOn ℝ univ f ∧ Slopes f β ∧
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M),
    (let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x ∈ Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x = 0) ∧
      (∀ x > b, d x = 1 ∧ e x = 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M),
    (let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x ∈ Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x = 0) ∧
      (∀ x > b, d x = 1 ∧ e x = 0 ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M),
    (let b := candidate M (q+r) r β w;
    Eligible M b ∧ ∀ x ≥ 0,
      Admissible M (q+r) x (barrier M b x) ∧
      terminalOpt M q r β x w = terminalValue M q r β x w (barrier M b x) ∧
      terminalOpt M q r β x w = (barrierValue M q r β b x w : EReal))) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) (x : ℝ) (i : E),
    (IsSwitchBarrier S i b x (switchBarrier S i b x) ∧
    switchAdmissible S i x (switchBarrier S i b x) ∧
    switchNPV S i (switchBarrier S i b x).L < ⊤ ∧
    ∀ π : Policy Ω, IsSwitchBarrier S i b x π →
      ∀ᵐ ω ∂S.Pmap i, ∀ t, π.L t ω = (switchBarrier S i b x).L t ω ∧
        π.R t ω = (switchBarrier S i b x).R t ω)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    (Bspace (V S β) ∧
    (∀ x ≥ 0, ∀ i, switchOpt S β x i = (V S β x i : EReal)) ∧
    (∀ i x y, 0 ≤ x → x ≤ y → y-x ≤ V S β y i-V S β x i ∧ V S β y i-V S β x i ≤ β*(y-x)) ∧
    ∀ b : E → ℝ, Barriers S b → Bspace (Vb S β b))) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    ((∀ f : ℝ → E → ℝ, Bspace f → Bspace (hat S β f)) ∧
    ∀ f h : ℝ → E → ℝ, Bspace f → Bspace h → supDist f h < ⊤ →
      supDist (hat S β f) (hat S β h) ≤ supDist f h)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    (∀ x ≥ 0, ∀ i : E,
    switchOpt S β x i =
      terminalOpt (S.single i) (S.q i) (exitRate S i) β x (fun y => hat S β (V S β) y i) ∧
    V S β x i = Gamma S β (V S β) x i)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b),
    (∀ x ≥ 0, ∀ i, Vb S β b x i = Tb S β b (Vb S β b) x i)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    (0 < K S ∧ K S < 1 ∧
    ∀ (b : E → ℝ) (f h : ℝ → E → ℝ), Barriers S b → Bspace f → Bspace h →
      supDist f h < ⊤ →
      supDist (Tb S β b f) (Tb S β b h) ≤ ENNReal.ofReal (K S)*supDist f h)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Bspace f),
    ((∀ i, ConcaveOn ℝ (Ici 0) (fun x => f x i) ∧
      (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y i-f x i ∧ f y i-f x i ≤ β*(y-x)) ∧
      ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (rightSlope (fun x => f x i)) atTop (𝓝 l)) →
    Dspace S β f)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Dspace S β f),
    (Dspace S β (Gamma S β f) ∧
    ∃ b : E → ℝ, Barriers S b ∧ ∀ x ≥ 0, ∀ i, Gamma S β f x i = Tb S β b f x i)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    ((∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h →
      (∀ x ≥ 0, ∀ i, f x i ≤ h x i) → ∀ x ≥ 0, ∀ i, Gamma S β f x i ≤ Gamma S β h x i) ∧
    ∀ f h : ℝ → E → ℝ, Dspace S β f → Dspace S β h → supDist f h < ⊤ →
      supDist (Gamma S β f) (Gamma S β h) ≤ ENNReal.ofReal (K S)*supDist f h)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    (∃ lo hi : ℝ → E → ℝ,
    Dspace S β lo ∧ Dspace S β hi ∧ supDist lo hi < ⊤ ∧
    (∀ x ≥ 0, ∀ i, lo x i = x+V S β 0 i ∧ lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i) ∧
    ∃ C : E → ℝ, ∀ x ≥ 0, ∀ i, hi x i = x+C i)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b),
    (supDist (V S β) (Vb S β b) < ⊤)) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (lo hi : ℝ → E → ℝ) (hl : Dspace S β lo) (hh : Dspace S β hi) (hd : supDist lo hi < ⊤) (hb : ∀ x ≥ 0, ∀ i, lo x i ≤ V S β x i ∧ V S β x i ≤ hi x i),
    (let l := fun n : ℕ => (Gamma S β)^[n] lo;
    let h := fun n : ℕ => (Gamma S β)^[n] hi;
    (∀ n x, 0 ≤ x → ∀ i, l n x i ≤ V S β x i ∧ V S β x i ≤ h n x i) ∧
    (∀ n, supDist (l n) (h n) ≤ (ENNReal.ofReal (K S))^n * supDist lo hi) ∧
    Tendsto (fun n => supDist (l n) (V S β)) atTop (𝓝 0) ∧
    Tendsto (fun n => supDist (h n) (V S β)) atTop (𝓝 0) ∧ Dspace S β (V S β))) ∧
  (∀ {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β),
    (∃ b : E → ℝ, Barriers S b ∧
    ∀ x ≥ 0, ∀ i, switchAdmissible S i x (switchBarrier S i b x) ∧
      switchOpt S β x i = switchValue S β i (switchBarrier S i b x) ∧
      V S β x i = Vb S β b x i)) := by
  exact ⟨@Mata2024.reflection_exists,
    @Mata2024.clock_reduction,
    @Mata2024.payoff_slopes,
    @Mata2024.lemma2_1,
    @Mata2024.barrier_comparison,
    @Mata2024.reserve_comparison,
    @Mata2024.lemma2_2,
    @Mata2024.lemma2_3,
    @Mata2024.candidate_properties,
    @Mata2024.zero_candidate_criterion,
    @Mata2024.barrier_cash_derivatives,
    @Mata2024.barrier_terminal_derivative,
    @Mata2024.zero_barrier_limit,
    @Mata2024.lemma2_4,
    @Mata2024.lemma3_1,
    @Mata2024.remark3_1,
    @Mata2024.verification_finite,
    @Mata2024.lemma3_2,
    @Mata2024.lemma3_3,
    @Mata2024.lemma3_4,
    @Mata2024.lemma3_5,
    @Mata2024.lemma3_6,
    @Mata2024.lemma3_7,
    @Mata2024.lemma3_8,
    @Mata2024.theorem3_1,
    @Mata2024.map_reflection,
    @Mata2024.map_value_bounds,
    @Mata2024.hat_properties,
    @Mata2024.proposition4_1,
    @Mata2024.proposition4_2,
    @Mata2024.corollary4_1,
    @Mata2024.proposition4_3,
    @Mata2024.remark4_5,
    @Mata2024.gamma_contraction,
    @Mata2024.lemma4_1,
    @Mata2024.lemma4_2,
    @Mata2024.proposition4_4,
    @Mata2024.theorem4_1⟩
