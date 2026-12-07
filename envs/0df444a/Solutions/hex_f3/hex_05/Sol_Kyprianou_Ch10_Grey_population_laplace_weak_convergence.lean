-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_laplace_weak_convergence
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T20:01:48.679709+00:00
-- url     : https://prove2.me/submissions/2b401a09-5f6a-4971-8d21-c77b339c5ba4

-- Round-9: the ne_top bound is 1, not the lintegral of 1 (the calc proves <= 1).
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_76.hex_76.Thm_Kyprianou_Ch10_Grey_compact_probability_moments_convergence
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The Laplace kernel is bounded by `1`. -/
private theorem expNegMass_le_one (θ : Time) (z : Mass) : expNegMass θ z ≤ 1 := by
  by_cases hz : z = ⊤
  · simp [expNegMass, hz]
  · simp only [expNegMass, hz, if_false]
    rw [ENNReal.ofReal_le_one]
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)

/-- Powers of the `θ = 1` kernel are the higher Laplace kernels, after `toReal`. -/
private theorem expNegMass_one_pow (n : ℕ) (hn : n ≠ 0) (z : Mass) :
    ((expNegMass 1 z).toReal) ^ n = (expNegMass (n : Time) z).toReal := by
  by_cases hz : z = ⊤
  · simp [expNegMass, hz, hn]
  · have h1 : expNegMass 1 z = ENNReal.ofReal (Real.exp (-(z.toReal))) := by
      simp only [expNegMass, hz, if_false]
      congr 2
      simp
    have hn' : expNegMass (n : Time) z
        = ENNReal.ofReal (Real.exp (-((n : ℝ) * z.toReal))) := by
      simp only [expNegMass, hz, if_false, NNReal.coe_natCast]
    rw [h1, hn', ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Bochner integral of the real Laplace kernel is the `toReal` of the lintegral. -/
private theorem integral_expNegMass_toReal (θ : Time) (hθ : 0 < θ) (μ : Measure Mass) :
    ∫ z, (expNegMass θ z).toReal ∂μ = (∫⁻ z, expNegMass θ z ∂μ).toReal := by
  have hcont : Continuous (fun z : Mass => (expNegMass θ z).toReal) :=
    (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).2
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all μ (fun z => ENNReal.toReal_nonneg))
    hcont.stronglyMeasurable.aestronglyMeasurable]
  congr 1
  exact lintegral_congr_ae (ae_of_all μ (fun z =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (expNegMass_le_one θ z))))

theorem solution {ι : Type} (P : ι → ProbabilityMeasure Mass) (l : Filter ι) [NeBot l]
    (L : Time → Mass)
    (hL : ∀ θ : Time, 0 < θ →
      Tendsto (fun t => ∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)) l (nhds (L θ)))
    (h0 : Tendsto L (nhdsWithin (0 : Time) (Ioi 0)) (nhds 1)) :
    ∃ Q : ProbabilityMeasure Mass, Tendsto P l (nhds Q) ∧ (Q : Measure Mass) {⊤} = 0 ∧
      ∀ θ : Time, 0 < θ → (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)) = L θ := by
  -- The injective coordinate for the compact moment problem.
  set g : C(Mass, ℝ) :=
    ⟨fun z => (expNegMass 1 z).toReal,
      (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 one_pos).2⟩ with hg_def
  have hg : Function.Injective g := by
    intro a b hab
    simp only [hg_def, ContinuousMap.coe_mk] at hab
    by_cases ha : a = ⊤
    · subst ha
      by_cases hb : b = ⊤
      · exact hb.symm
      · exfalso
        rw [expNegMass_positive_infinity] at hab
        simp only [ENNReal.toReal_zero] at hab
        have : expNegMass 1 b = ENNReal.ofReal (Real.exp (-(b.toReal))) := by
          simp only [expNegMass, hb, if_false]
          congr 2
          simp
        rw [this, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hab
        exact (Real.exp_pos _).ne' hab.symm
    · by_cases hb : b = ⊤
      · exfalso
        rw [hb, expNegMass_positive_infinity] at hab
        simp only [ENNReal.toReal_zero] at hab
        have : expNegMass 1 a = ENNReal.ofReal (Real.exp (-(a.toReal))) := by
          simp only [expNegMass, ha, if_false]
          congr 2
          simp
        rw [this, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hab
        exact (Real.exp_pos _).ne' hab
      · have ea : expNegMass 1 a = ENNReal.ofReal (Real.exp (-(a.toReal))) := by
          simp only [expNegMass, ha, if_false]
          congr 2
          simp
        have eb : expNegMass 1 b = ENNReal.ofReal (Real.exp (-(b.toReal))) := by
          simp only [expNegMass, hb, if_false]
          congr 2
          simp
        rw [ea, eb, ENNReal.toReal_ofReal (Real.exp_nonneg _),
          ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hab
        have h2 : a.toReal = b.toReal := by
          have := Real.exp_injective hab
          simpa using this
        have h4 : a.toNNReal = b.toNNReal := by
          apply NNReal.coe_injective
          exact h2
        have h5 : ((a.toNNReal : ℝ≥0) : Mass) = ((b.toNNReal : ℝ≥0) : Mass) :=
          congrArg _ h4
        rwa [ENNReal.coe_toNNReal ha, ENNReal.coe_toNNReal hb] at h5
  -- The limiting moments.
  set a : ℕ → ℝ := fun n => if n = 0 then 1 else (L (n : Time)).toReal with ha_def
  have hLle : ∀ θ : Time, 0 < θ → L θ ≤ 1 := by
    intro θ hθ
    apply le_of_tendsto (hL θ hθ)
    refine Eventually.of_forall (fun t => ?_)
    calc (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass))
        ≤ ∫⁻ z, (1 : Mass) ∂(P t : Measure Mass) :=
          lintegral_mono (fun z => expNegMass_le_one θ z)
      _ = 1 := by simp
  have hmom : ∀ n : ℕ, Tendsto (fun t => ∫ x, g x ^ n ∂(P t : Measure Mass)) l (nhds (a n)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [ha_def, if_pos rfl]
      simp only [pow_zero]
      have : (fun t => ∫ x, (1 : ℝ) ∂(P t : Measure Mass)) = fun _ => (1 : ℝ) := by
        funext t
        simp
      rw [this]
      exact tendsto_const_nhds
    · have hnθ : (0 : Time) < (n : Time) := by
        rw [Nat.cast_pos]
        exact Nat.pos_of_ne_zero hn
      simp only [ha_def, if_neg hn]
      have hfun : (fun t => ∫ x, g x ^ n ∂(P t : Measure Mass))
          = fun t => (∫⁻ z, expNegMass (n : Time) z ∂(P t : Measure Mass)).toReal := by
        funext t
        rw [← integral_expNegMass_toReal (n : Time) hnθ]
        apply integral_congr_ae
        refine ae_of_all _ (fun z => ?_)
        show ((expNegMass 1 z).toReal) ^ n = (expNegMass (n : Time) z).toReal
        exact expNegMass_one_pow n hn z
      rw [hfun]
      exact ((ENNReal.continuousAt_toReal
        (ne_top_of_le_ne_top (by simp) (hLle (n : Time) hnθ))).tendsto).comp
        (hL (n : Time) hnθ)
  obtain ⟨Q, hQconv, hQmom⟩ :=
    Kyprianou.Ch10.Grey.compact_probability_moments_convergence g hg P l a hmom
  -- The Laplace transform of `Q` is `L`, by weak convergence and uniqueness of limits.
  have hLap : ∀ θ : Time, 0 < θ → (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)) = L θ := by
    intro θ hθ
    have hcontθ : Continuous (fun z : Mass => (expNegMass θ z).toReal) :=
      (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).2
    let Fθ : BoundedContinuousFunction Mass ℝ :=
      ⟨⟨fun z => (expNegMass θ z).toReal, hcontθ⟩, ⟨1, by
        intro x y
        show dist (expNegMass θ x).toReal (expNegMass θ y).toReal ≤ 1
        rw [Real.dist_eq]
        have hx0 : 0 ≤ (expNegMass θ x).toReal := ENNReal.toReal_nonneg
        have hx1 : (expNegMass θ x).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono ENNReal.one_ne_top (expNegMass_le_one θ x)
          simpa using h
        have hy0 : 0 ≤ (expNegMass θ y).toReal := ENNReal.toReal_nonneg
        have hy1 : (expNegMass θ y).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono ENNReal.one_ne_top (expNegMass_le_one θ y)
          simpa using h
        rw [abs_sub_le_iff]
        constructor <;> linarith⟩⟩
    have hweak : Tendsto (fun t => ∫ z, Fθ z ∂(P t : Measure Mass)) l
        (nhds (∫ z, Fθ z ∂(Q : Measure Mass))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQconv) Fθ
    have hreal : (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)).toReal = (L θ).toReal := by
      have e1 : Tendsto (fun t => (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)).toReal) l
          (nhds (L θ).toReal) :=
        ((ENNReal.continuousAt_toReal
          (ne_top_of_le_ne_top (by simp) (hLle θ hθ))).tendsto).comp (hL θ hθ)
      have e2 : Tendsto (fun t => (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)).toReal) l
          (nhds (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)).toReal) := by
        have hfun : (fun t => (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)).toReal)
            = fun t => ∫ z, Fθ z ∂(P t : Measure Mass) := by
          funext t
          show (∫⁻ z, expNegMass θ z ∂(P t : Measure Mass)).toReal
              = ∫ z, (expNegMass θ z).toReal ∂(P t : Measure Mass)
          rw [integral_expNegMass_toReal θ hθ]
        have hlim : (∫ z, Fθ z ∂(Q : Measure Mass))
            = (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)).toReal := by
          show ∫ z, (expNegMass θ z).toReal ∂(Q : Measure Mass)
              = (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass)).toReal
          rw [integral_expNegMass_toReal θ hθ]
        rw [← hfun, hlim] at hweak
        exact hweak
      exact tendsto_nhds_unique e2 e1
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top (show (1 : Mass) ≠ ⊤ by simp) (by
        calc (∫⁻ z, expNegMass θ z ∂(Q : Measure Mass))
            ≤ ∫⁻ z, (1 : Mass) ∂(Q : Measure Mass) :=
              lintegral_mono (fun z => expNegMass_le_one θ z)
          _ = 1 := by simp))
      (ne_top_of_le_ne_top (by simp) (hLle θ hθ))).mp hreal
  -- `Q` has no atom at infinity: send `θ → 0` along `1 / (n + 1)`.
  have htop : (Q : Measure Mass) {⊤} = 0 := by
    set θseq : ℕ → Time := fun n => Real.toNNReal (1 / (n + 1 : ℝ)) with hθseq_def
    have hθpos : ∀ n, 0 < θseq n := by
      intro n
      rw [hθseq_def]
      simp only []
      exact Real.toNNReal_pos.mpr (by positivity)
    have hθlim : Tendsto θseq atTop (nhdsWithin (0 : Time) (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← NNReal.tendsto_coe]
        have hcoe : ∀ n, ((θseq n : Time) : ℝ) = 1 / (n + 1 : ℝ) := by
          intro n
          have hnn : (0:ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
          rw [hθseq_def]
          exact Real.coe_toNNReal _ hnn
        simp only [hcoe, NNReal.coe_zero]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact Eventually.of_forall (fun n => hθpos n)
    have hLseq : Tendsto (fun n => ∫⁻ z, expNegMass (θseq n) z ∂(Q : Measure Mass))
        atTop (nhds 1) := by
      have h := h0.comp hθlim
      have hfun : (fun n => ∫⁻ z, expNegMass (θseq n) z ∂(Q : Measure Mass))
          = fun n => L (θseq n) := funext (fun n => hLap (θseq n) (hθpos n))
      rw [hfun]
      exact h
    have hDCT : Tendsto (fun n => ∫⁻ z, expNegMass (θseq n) z ∂(Q : Measure Mass))
        atTop (nhds ((Q : Measure Mass) {⊤}ᶜ)) := by
      have hlim : (∫⁻ z, Set.indicator {⊤}ᶜ (fun _ => (1 : Mass)) z ∂(Q : Measure Mass))
          = (Q : Measure Mass) {⊤}ᶜ := by
        rw [lintegral_indicator (measurableSet_singleton ⊤).compl]
        simp
      rw [← hlim]
      apply tendsto_lintegral_of_dominated_convergence (bound := fun _ => (1 : Mass))
      · intro n
        exact ((Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous
          (θseq n) (hθpos n)).1).measurable
      · intro n
        exact ae_of_all _ (fun z => expNegMass_le_one (θseq n) z)
      · simp
      · refine ae_of_all _ (fun z => ?_)
        by_cases hz : z = ⊤
        · subst hz
          have hnot : (⊤ : Mass) ∉ ({⊤}ᶜ : Set Mass) := by simp
          have hind : Set.indicator {⊤}ᶜ (fun _ => (1 : Mass)) (⊤ : Mass) = 0 :=
            Set.indicator_of_notMem hnot _
          rw [hind]
          simpa only [expNegMass_positive_infinity] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Mass)) atTop (nhds 0))
        · have hind : Set.indicator {⊤}ᶜ (fun _ => (1 : Mass)) z = 1 :=
            Set.indicator_of_mem (by simp [hz]) _
          rw [hind]
          have hcoe : ∀ n, ((θseq n : ℝ)) = 1 / (n + 1 : ℝ) := by
            intro n
            have hnn : (0:ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
            rw [hθseq_def]
            exact Real.coe_toNNReal _ hnn
          have harg : Tendsto (fun n => -((θseq n : ℝ) * z.toReal)) atTop (nhds 0) := by
            have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => ((θseq n : ℝ)) * z.toReal) atTop
                (nhds (0 * z.toReal)) :=
              (h1.mul tendsto_const_nhds).congr (fun n => by rw [hcoe n])
            simpa using h2.neg
          have h3 := (ENNReal.continuous_ofReal.tendsto _).comp
            ((Real.continuous_exp.tendsto _).comp harg)
          have hfun : (fun n => expNegMass (θseq n) z)
              = fun n => ENNReal.ofReal (Real.exp (-((θseq n : ℝ) * z.toReal))) := by
            funext n
            simp only [expNegMass, hz, if_false]
          rw [hfun]
          rw [show ENNReal.ofReal (Real.exp 0) = (1 : Mass) by simp] at h3
          exact h3.congr (fun n => rfl)
    have hcompl : (Q : Measure Mass) {⊤}ᶜ = 1 :=
      tendsto_nhds_unique hDCT hLseq
    have huniv : (Q : Measure Mass) {⊤} + (Q : Measure Mass) {⊤}ᶜ = 1 := by
      have h := measure_union (μ := (Q : Measure Mass)) disjoint_compl_right
        (measurableSet_singleton ⊤).compl
      rw [Set.union_compl_self, measure_univ] at h
      exact h.symm
    rw [hcompl] at huniv
    have hfin : (Q : Measure Mass) {⊤} ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
    have htoReal := congrArg ENNReal.toReal huniv
    rw [ENNReal.toReal_add hfin (by simp), ENNReal.toReal_one] at htoReal
    have hz : ((Q : Measure Mass) {⊤}).toReal = 0 := by linarith
    rcases (ENNReal.toReal_eq_zero_iff _).mp hz with h | h
    · exact h
    · exact absurd h hfin
  exact ⟨Q, hQconv, htop, hLap⟩
