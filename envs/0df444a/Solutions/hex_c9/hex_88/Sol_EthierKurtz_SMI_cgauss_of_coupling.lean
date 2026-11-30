-- Prove2me | solution 1 for EthierKurtz.SMI.cgauss_of_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:36.709731+00:00
-- url     : https://prove2.me/submissions/1aa6e0d9-b0b7-4e09-af2e-21874b1229ba

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.CgaussAux

lemma cont_psi : Continuous fun r : ℝ => WithLp.toLp 2 (fun _ : Fin 1 => r) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

lemma norm_psi_sub (a b : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 => a) - WithLp.toLp 2 (fun _ : Fin 1 => b)‖ = |a - b| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma ev_abs_lt {m : ℕ} {f : ℕ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ} {T : ℝ}
    (h : Tendsto (fun n => BellWilliams2001.ThresholdPolicy.supDist (f n) g T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 T, ∀ i, |f n s i - g s i| < ε := by
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))] with n hn s hs i
  have h1 : ENNReal.ofReal (∑ j, |f n s j - g s j|) ≤
      BellWilliams2001.ThresholdPolicy.supDist (f n) g T :=
    le_iSup₂ (f := fun (s : ℝ) (_ : s ∈ Icc 0 T) => ENNReal.ofReal (∑ j, |f n s j - g s j|)) s hs
  have h2 : |f n s i - g s i| ≤ ∑ j, |f n s j - g s j| :=
    Finset.single_le_sum (f := fun j => |f n s j - g s j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 := (ENNReal.ofReal_lt_ofReal_iff hε).1 (lt_of_le_of_lt h1 hn)
  linarith

lemma approx_rat (f : ℝ → ℝ) {x : ℝ} (hx : ContinuousWithinAt f (Ici x) x) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) : ∃ q : ℚ, x < q ∧ (q : ℝ) < x + r ∧ |f q - f x| < ε := by
  obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.1 hx ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + min r η by
    have := lt_min hr hη; linarith)
  refine ⟨q, hq1, lt_of_lt_of_le hq2 (by linarith [min_le_left r η]), ?_⟩
  have := @h (q : ℝ) (le_of_lt hq1) (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right r η])
  rwa [Real.dist_eq] at this

lemma rc_of_unif (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hg : ∀ n t, 0 ≤ t → ContinuousWithinAt (g n) (Ici t) t)
    (hu : ∀ T, 0 ≤ T → ∀ ε > 0, ∃ n, ∀ s ∈ Icc 0 T, |g n s - f s| < ε) :
    ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := hu (t + 1) (by linarith) (ε / 3) (by linarith)
  obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.1 (hg n t ht) (ε / 3) (by linarith)
  refine ⟨min η 1, lt_min hη one_pos, fun {s} hs hst => ?_⟩
  have hs' : s ∈ Icc 0 (t + 1) := by
    simp only [mem_Ici] at hs
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hst
    exact ⟨by linarith, by linarith [min_le_right η 1]⟩
  have h1 := hn s hs'
  have h2 := hn t ⟨ht, by linarith⟩
  have h3 := h hs (lt_of_lt_of_le hst (min_le_left _ _))
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma cont_of_G (f : ℝ → ℝ) (hrc : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ici t) t)
    (hG : ∀ T m : ℕ, ∃ δ : ℚ, 0 < δ ∧ ∀ q1 q2 : ℚ, 0 ≤ (q1 : ℝ) → (q1 : ℝ) ≤ T →
      0 ≤ (q2 : ℝ) → (q2 : ℝ) ≤ T → |(q1 : ℝ) - q2| < δ → |f q1 - f q2| ≤ 1 / (m + 1)) :
    Continuous (fun s : ℝ≥0 => f s) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
  obtain ⟨T, hT⟩ := exists_nat_gt ((t : ℝ) + 1)
  obtain ⟨δ, hδ, hGδ⟩ := hG T m
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  refine ⟨min ((δ : ℝ) / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun {s} hst => ?_⟩
  rw [NNReal.dist_eq, abs_lt] at hst
  have hm1 := min_le_left ((δ : ℝ) / 2) (1 / 2)
  have hm2 := min_le_right ((δ : ℝ) / 2) (1 / 2)
  have hr : (0 : ℝ) < min ((δ : ℝ) / 4) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hr1 := min_le_left ((δ : ℝ) / 4) (1 / 4)
  have hr2 := min_le_right ((δ : ℝ) / 4) (1 / 4)
  obtain ⟨qs, hqs1, hqs2, hqs3⟩ := approx_rat f (hrc s s.2) hr (show 0 < ε / 3 by linarith)
  obtain ⟨qt, hqt1, hqt2, hqt3⟩ := approx_rat f (hrc t t.2) hr (show 0 < ε / 3 by linarith)
  have hs0 := s.2
  have ht0 := t.2
  have key := hGδ qs qt (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq]
  rw [abs_lt] at hqs3 hqt3 ⊢
  rw [abs_le] at key
  constructor <;> linarith [key.1, key.2, hqs3.1, hqs3.2, hqt3.1, hqt3.2]


lemma D_of_nn (u : ℝ≥0 → ℝ) (h : (∀ t, ContinuousWithinAt u (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto u (𝓝[<] t) (𝓝 a)) :
    (∀ t, ContinuousWithinAt (fun s => WithLp.toLp 2 (fun _ : Fin 1 => u s)) (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => WithLp.toLp 2 (fun _ : Fin 1 => u s))
        (𝓝[<] t) (𝓝 a) := by
  refine ⟨fun t => cont_psi.continuousAt.comp_continuousWithinAt (h.1 t), fun t ht => ?_⟩
  obtain ⟨a, ha⟩ := h.2 t ht
  exact ⟨_, (cont_psi.tendsto a).comp ha⟩

lemma nn_of_real (u : ℝ → ℝ) (h : BellWilliams2001.ThresholdPolicy.IsCadlag u) :
    (∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => u s) (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s : ℝ≥0 => u s) (𝓝[<] t) (𝓝 a) := by
  refine ⟨fun t => (h.1 t t.2).comp NNReal.continuous_coe.continuousWithinAt
    (fun s hs => NNReal.coe_le_coe.2 hs), fun t ht => ?_⟩
  obtain ⟨l, hl⟩ := h.2 t (by exact_mod_cast ht)
  exact ⟨l, hl.comp (NNReal.continuous_coe.continuousWithinAt.tendsto_nhdsWithin
    (fun s hs => NNReal.coe_lt_coe.2 hs))⟩

/-- The countable modulus-of-continuity set. -/
def G : Set (ℝ≥0 → Fin 1 → ℝ) :=
  {f | ∀ T m : ℕ, ∃ δ : ℚ, 0 < δ ∧ ∀ q1 q2 : ℚ, 0 ≤ (q1 : ℝ) → (q1 : ℝ) ≤ T →
      0 ≤ (q2 : ℝ) → (q2 : ℝ) ≤ T → |(q1 : ℝ) - q2| < δ →
        |f (Real.toNNReal q1) 0 - f (Real.toNNReal q2) 0| ≤ 1 / (m + 1)}

lemma measurableSet_G : MeasurableSet G := by
  unfold G
  rw [measurableSet_setOfPred]
  refine Measurable.forall fun T => Measurable.forall fun m => Measurable.exists fun δ =>
    Measurable.and measurable_const (Measurable.forall fun q1 => Measurable.forall fun q2 =>
      Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp
        measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const ?_)))))
  exact measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) measurable_const)

lemma mem_G_of_continuous (w : ℝ≥0 → ℝ) (hw : Continuous w) :
    (fun t : ℝ≥0 => fun _ : Fin 1 => w t) ∈ G := by
  intro T m
  set h : ℝ → ℝ := fun r => w r.toNNReal with hh
  have hc : Continuous h := hw.comp continuous_real_toNNReal
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / (m + 1)) (by positivity)
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn hδ
  refine ⟨d, by exact_mod_cast hd1, fun q1 q2 h1 h2 h3 h4 h5 => ?_⟩
  have := hδ' (q1 : ℝ) ⟨h1, h2⟩ (q2 : ℝ) ⟨h3, h4⟩ (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at this
  exact le_of_lt this


lemma aem_subtype {α β : Type*} [MeasurableSpace β] {_ : MeasurableSpace α} {μ : Measure α}
    {p : β → Prop} (f : α → Subtype p) (h : AEMeasurable (fun a => (f a).val) μ) :
    AEMeasurable f μ :=
  h.subtype_mk (s := {x | p x}) (hfs := fun a => (f a).2)

lemma conv_of_M {E : Type*} [NormedAddCommGroup E] (x : ℝ≥0 → E) (hx : Continuous x)
    (y : ℕ → ℝ≥0 → E) (hy : ∀ n t, ContinuousWithinAt (y n) (Ici t) t)
    (h : ∀ T m : ℕ, ∃ N, ∀ n ≥ N, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
      ‖y n (Real.toNNReal q) - x (Real.toNNReal q)‖ ≤ 1 / (m + 1)) :
    ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖y n t - x t‖ < ε := by
  intro T ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨Tn, hTn⟩ := exists_nat_gt ((T : ℝ) + 1)
  obtain ⟨N, hN⟩ := h Tn m
  refine eventually_atTop.2 ⟨N, fun n hn t ht => ?_⟩
  have hd : ContinuousWithinAt (fun s => ‖y n s - x s‖) (Ici t) t :=
    ((hy n t).sub hx.continuousWithinAt).norm
  have hd' : ContinuousWithinAt (fun r : ℝ => ‖y n r.toNNReal - x r.toNNReal‖) (Ici (t : ℝ))
      (t : ℝ) :=
    hd.comp_of_eq continuous_real_toNNReal.continuousWithinAt
      (fun r hr => by
        have := Real.toNNReal_le_toNNReal (show (t : ℝ) ≤ r from hr)
        rwa [Real.toNNReal_coe] at this)
      (by simp)
  obtain ⟨q, hq1, hq2, hq3⟩ := approx_rat _ hd' one_pos (show 0 < ε - 1 / (m + 1) by linarith)
  have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
  have hb := hN n hn q (by linarith [t.2]) (by linarith)
  rw [Real.toNNReal_coe, abs_lt] at hq3
  linarith [hq3.1]

end EthierKurtz.SMI.CgaussAux

open EthierKurtz.SMI.CgaussAux in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (v : ℝ) (hv : 0 ≤ v)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hWlaw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)))
    (hcoup : BellWilliams2001.ThresholdPolicy.CouplingConverges P P'
      (fun n ω (t : ℝ) => fun _ : Fin 1 => X n t.toNNReal ω)
      (fun ω (t : ℝ) => fun _ : Fin 1 => W t.toNNReal ω)) :
    EthierKurtz.ConvergesToContinuousGaussian (fun _ : ℕ => P)
      (fun n t ω => WithLp.toLp 2 (fun _ : Fin 1 => X n t ω)) (fun t _ _ => (t : ℝ) * v) := by
  classical
  obtain ⟨Ω'', mΩ'', P'', Y, Ylim, hP'', hYev, hYlim, hYcad, hconv⟩ := hcoup
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hYev
  set A : Set Ω'' := {ω | (fun t : ℝ≥0 => Ylim ω t) ∈ G ∧ ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun n => BellWilliams2001.ThresholdPolicy.supDist (Y n ω) (Ylim ω) t) atTop
      (𝓝 0)} with hAdef
  have hA : ∀ᵐ ω ∂P'', ω ∈ A := by
    have h1 : ∀ᵐ ω ∂P'', (fun t : ℝ≥0 => Ylim ω t) ∈ G := by
      refine hYlim.symm.ae_mem_snd measurableSet_G (ae_of_all _ fun ω => ?_)
      have := mem_G_of_continuous (fun t => W t ω) (hWc ω)
      convert this using 2 with t
      simp [Real.toNNReal_coe]
    filter_upwards [h1, hconv] with ω h1 h2
    exact ⟨h1, h2⟩
  have hcontA : ∀ ω ∈ A, Continuous (fun s : ℝ≥0 => WithLp.toLp 2 (fun _ : Fin 1 => Ylim ω s 0)) := by
    intro ω hω
    have hrc := rc_of_unif (fun n r => Y n ω r 0) (fun r => Ylim ω r 0)
      (fun n t ht => (hYcad n ω 0).1 t ht)
      (fun T hT ε hε => (ev_abs_lt (hω.2 T hT) hε).exists.imp fun n hn s hs => hn s hs 0)
    refine cont_psi.comp (cont_of_G _ hrc fun T m => ?_)
    obtain ⟨δ, hδ, h⟩ := hω.1 T m
    refine ⟨δ, hδ, fun q1 q2 h1 h2 h3 h4 h5 => ?_⟩
    have := h q1 q2 h1 h2 h3 h4 h5
    dsimp only at this
    rwa [Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h3] at this
  obtain ⟨z1, hz1⟩ : ∃ z1 : Ω'' → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x},
      ∀ ω ∈ A, (z1 ω).val = fun s : ℝ≥0 => WithLp.toLp 2 (fun _ : Fin 1 => Ylim ω s 0) :=
    ⟨fun ω => if h : ω ∈ A then ⟨_, hcontA ω h⟩ else ⟨0, continuous_const⟩,
      fun ω hω => by simp [hω]⟩
  obtain ⟨dY, hdY⟩ : ∃ dY : ℕ → Ω'' → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)},
      ∀ n ω, (dY n ω).val = fun s : ℝ≥0 => WithLp.toLp 2 (fun _ : Fin 1 => Y n ω s 0) :=
    ⟨fun n ω => ⟨_, D_of_nn _ (nn_of_real _ (hYcad n ω 0))⟩, fun n ω => rfl⟩
  obtain ⟨dX, hdX⟩ : ∃ dX : ℕ → Ω → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)},
      ∀ n ω, (dX n ω).val = fun s : ℝ≥0 => WithLp.toLp 2 (fun _ : Fin 1 => X n s ω) :=
    ⟨fun n ω => ⟨_, D_of_nn _ (hcadlag n ω)⟩, fun n ω => rfl⟩
  have hLm : Measurable (fun (f : ℝ≥0 → Fin 1 → ℝ) (s : ℝ≥0) =>
      WithLp.toLp 2 (fun _ : Fin 1 => f s 0)) :=
    measurable_pi_lambda _ fun s => cont_psi.measurable.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply s))
  have hXm : ∀ n, Measurable (fun ω (s : ℝ≥0) => WithLp.toLp 2 (fun _ : Fin 1 => X n s ω)) :=
    fun n => measurable_pi_lambda _ fun s => cont_psi.measurable.comp (hmeas n s)
  have hz1m : AEMeasurable z1 P'' := by
    refine aem_subtype z1 ((hLm.comp_aemeasurable hYlim.aemeasurable_fst).congr ?_)
    filter_upwards [hA] with ω hω
    exact (hz1 ω hω).symm
  have hdYm : ∀ n, N0 ≤ n → AEMeasurable (dY n) P'' := by
    intro n hn
    refine aem_subtype (dY n) ?_
    simp_rw [hdY]
    exact hLm.comp_aemeasurable (hN0 n hn).aemeasurable_fst
  have hdXm : ∀ n, Measurable (dX n) := by
    intro n
    refine Measurable.subtype_mk ?_
    simp_rw [hdX]
    exact hXm n
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (P''.prod P) P'' :=
    Measure.quasiMeasurePreserving_fst
  set Φ : Ω'' × Ω → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
      (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) :=
    fun p => (z1 p.1, fun n => if N0 ≤ n then dY n p.1 else dX n p.2) with hΦdef
  have hΦ : AEMeasurable Φ (P''.prod P) := by
    refine (hz1m.comp_quasiMeasurePreserving hfst).prodMk (aemeasurable_pi_lambda _ fun n => ?_)
    by_cases h : N0 ≤ n
    · simp only [h, if_true]
      exact (hdYm n h).comp_quasiMeasurePreserving hfst
    · simp only [h, if_false]
      exact ((hdXm n).comp measurable_snd).aemeasurable
  refine ⟨Measure.map Φ (P''.prod P), Measure.isProbabilityMeasure_map hΦ, ?_, ?_, ?_⟩
  · intro n
    have hg : Measurable (fun z : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
      (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) => (z.2 n).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hΦ]
    by_cases h : N0 ≤ n
    · have e : (fun z : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
          (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
            (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
              ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) => (z.2 n).val) ∘ Φ =
          ((fun (f : ℝ≥0 → Fin 1 → ℝ) (s : ℝ≥0) => WithLp.toLp 2 (fun _ : Fin 1 => f s 0)) ∘
            (fun ω (t : ℝ≥0) => Y n ω t)) ∘ Prod.fst := by
        funext p
        simp [hΦdef, h, hdY]
      rw [e, ← AEMeasurable.map_map_of_aemeasurable (by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
          exact hLm.comp_aemeasurable (hN0 n h).aemeasurable_fst) measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul, ((hN0 n h).comp hLm).map_eq]
      congr 1
      funext ω t
      simp [Real.toNNReal_coe]
    · have e : (fun z : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
          (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
            (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
              ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) => (z.2 n).val) ∘ Φ =
          (fun ω (s : ℝ≥0) => WithLp.toLp 2 (fun _ : Fin 1 => X n s ω)) ∘ Prod.snd := by
        funext p
        simp [hΦdef, h, hdX]
      rw [e, ← Measure.map_map (hXm n) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
  · intro k t
    have hgc : Measurable (fun z : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
      (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) =>
          WithLp.toLp 2 (fun ki : Fin k × Fin 1 => z.1.val (t ki.1) ki.2)) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun ki => ?_)
      have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x ki.2) :=
        ((continuous_apply ki.2).comp (PiLp.continuous_ofLp 2 _)).measurable
      exact h1.comp ((measurable_pi_apply (t ki.1)).comp
        (measurable_subtype_coe.comp measurable_fst))
    have hF : Measurable (fun f : ℝ≥0 → Fin 1 → ℝ =>
        WithLp.toLp 2 (fun ki : Fin k × Fin 1 => f (t ki.1) 0)) := by
      refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun ki => ?_)
      exact (measurable_pi_apply 0).comp (measurable_pi_apply (t ki.1))
    rw [AEMeasurable.map_map_of_aemeasurable hgc.aemeasurable hΦ]
    have e : (fun z : {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
      (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)}) =>
          WithLp.toLp 2 (fun ki : Fin k × Fin 1 => z.1.val (t ki.1) ki.2)) ∘ Φ =ᵐ[P''.prod P]
        ((fun f : ℝ≥0 → Fin 1 → ℝ => WithLp.toLp 2 (fun ki : Fin k × Fin 1 => f (t ki.1) 0)) ∘
          (fun ω (t : ℝ≥0) => Ylim ω t)) ∘ Prod.fst := by
      filter_upwards [hfst.ae hA] with p hp
      simp [hΦdef, hz1 _ hp]
    rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable (by
          rw [Measure.map_fst_prod, measure_univ, one_smul]
          exact hF.comp_aemeasurable hYlim.aemeasurable_fst) measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul, (hYlim.comp hF).map_eq]
    have e2 : ((fun f : ℝ≥0 → Fin 1 → ℝ =>
        WithLp.toLp 2 (fun ki : Fin k × Fin 1 => f (t ki.1) 0)) ∘
          (fun ω (t : ℝ≥0) => (fun ω (t : ℝ) => fun _ : Fin 1 => W t.toNNReal ω) ω t)) =
        fun ω => WithLp.toLp 2 (fun ki : Fin k × Fin 1 => W (t ki.1) ω) := by
      funext ω
      simp [Real.toNNReal_coe]
    rw [e2, hWlaw (Fin k × Fin 1) (fun ki => t ki.1)]
    congr 1
    ext i j
    simp [NNReal.coe_min, mul_comm]
  · set M : Set ({x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) // Continuous x} ×
      (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) //
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)})) :=
      {z | ∀ T m : ℕ, ∃ N, ∀ n ≥ N, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T →
        ‖(z.2 n).val (Real.toNNReal q) - z.1.val (Real.toNNReal q)‖ ≤ 1 / (m + 1)} with hMdef
    have hMm : MeasurableSet M := by
      rw [hMdef, measurableSet_setOfPred]
      refine Measurable.forall fun T => Measurable.forall fun m => Measurable.exists fun N =>
        Measurable.forall fun n => Measurable.imp measurable_const (Measurable.forall fun q =>
          Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
      refine measurableSet_setOfPred.1 (measurableSet_le (Measurable.norm (Measurable.sub ?_ ?_))
        measurable_const)
      · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp
          ((measurable_pi_apply n).comp measurable_snd))
      · exact (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
    have hΦM : ∀ᵐ p ∂(P''.prod P), Φ p ∈ M := by
      filter_upwards [hfst.ae hA] with p hp
      intro T m
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_abs_lt (hp.2 T (by positivity))
        (show (0 : ℝ) < 1 / (m + 1) by positivity)).and (eventually_ge_atTop N0))
      refine ⟨N, fun n hn q hq0 hqT => ?_⟩
      obtain ⟨h1, h2⟩ := hN n hn
      simp only [hΦdef, if_pos h2, hdY, hz1 _ hp]
      rw [norm_psi_sub, Real.coe_toNNReal _ hq0]
      exact le_of_lt (h1 q ⟨hq0, hqT⟩ 0)
    refine ((ae_map_iff hΦ hMm).2 hΦM).mono fun z hz => ?_
    exact conv_of_M z.1.val z.1.2 (fun n => (z.2 n).val) (fun n t => (z.2 n).2.1 t) hz
