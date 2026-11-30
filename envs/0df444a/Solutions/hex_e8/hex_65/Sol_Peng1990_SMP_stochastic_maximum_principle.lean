-- Prove2me | solution 1 for Peng1990.SMP.stochastic_maximum_principle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:21:17.846965+00:00
-- url     : https://prove2.me/submissions/ffebcd9b-8e4f-4fb5-8d40-b9f29fe3e62c

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc
import Theorems.hex_ea.hex_b8.Thm_Peng1990_SMP_first_adjoint_exists
import Theorems.hex_b5.hex_8c.Thm_Peng1990_SMP_second_adjoint_exists
import Theorems.hex_3c.hex_90.Thm_Peng1990_SMP_spike_expansion

section
open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix

namespace Peng1990.SMP.Final

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ}

lemma trace_vecMulVec_mul (a : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (Matrix.vecMulVec a a * M) = a ⬝ᵥ (M *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sym_dot (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (a b : Fin n → ℝ) :
    b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

lemma alg (cp : ControlProblem n k d) (x : Fin n → ℝ) (u v : Fin k → ℝ) (p : Fin n → ℝ)
    (K : Fin d → Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (ham cp x v p (fun j => K j - M *ᵥ cp.σ j x u)
        + (1 / 2 : ℝ) * Matrix.trace (sigmaSigmaT cp x v * M))
      - (ham cp x u p (fun j => K j - M *ᵥ cp.σ j x u)
        + (1 / 2 : ℝ) * Matrix.trace (sigmaSigmaT cp x u * M))
      = deltaH cp x u v p K M := by
  simp only [ham, deltaH, sigmaSigmaT, Finset.sum_mul, Matrix.trace_sum, trace_vecMulVec_mul]
  have hj : ∀ j, (K j - M *ᵥ cp.σ j x u) ⬝ᵥ cp.σ j x v + (1/2:ℝ) * (cp.σ j x v ⬝ᵥ (M *ᵥ cp.σ j x v))
      - ((K j - M *ᵥ cp.σ j x u) ⬝ᵥ cp.σ j x u + (1/2:ℝ) * (cp.σ j x u ⬝ᵥ (M *ᵥ cp.σ j x u)))
      = K j ⬝ᵥ cp.σ j x v - K j ⬝ᵥ cp.σ j x u + (1/2:ℝ) * ((cp.σ j x v - cp.σ j x u) ⬝ᵥ
          (M *ᵥ (cp.σ j x v - cp.σ j x u))) := by
    intro j
    have h1 := sym_dot M hM (cp.σ j x v) (cp.σ j x u)
    simp only [sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub]
    rw [dotProduct_comm (M *ᵥ cp.σ j x u) (cp.σ j x v), dotProduct_comm (M *ᵥ cp.σ j x u) (cp.σ j x u)]
    linarith
  rw [← sub_eq_zero]
  have hz : ∑ j, (((K j - M *ᵥ cp.σ j x u) ⬝ᵥ cp.σ j x v + (1/2:ℝ) * (cp.σ j x v ⬝ᵥ (M *ᵥ cp.σ j x v))
      - ((K j - M *ᵥ cp.σ j x u) ⬝ᵥ cp.σ j x u + (1/2:ℝ) * (cp.σ j x u ⬝ᵥ (M *ᵥ cp.σ j x u))))
      - (K j ⬝ᵥ cp.σ j x v - K j ⬝ᵥ cp.σ j x u + (1/2:ℝ) * ((cp.σ j x v - cp.σ j x u) ⬝ᵥ
          (M *ᵥ (cp.σ j x v - cp.σ j x u))))) = 0 :=
    Finset.sum_eq_zero fun j _ => sub_eq_zero.2 (hj j)
  rw [← hz]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

lemma meas_min {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 G) (N : ℝ≥0) :
    Measurable (fun q : ℝ × Ω => G (min q.1.toNNReal N) q.2) := by
  have h1 : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
      (fun p : Set.Iic N × Ω => G p.1 p.2) :=
    (hG N).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le N)))
  have h2 : Measurable (fun q : ℝ × Ω =>
      ((⟨min q.1.toNNReal N, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic N), q.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact ((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
  exact h1.measurable.comp h2

lemma meas_prog {𝓕 : Filtration ℝ≥0 mΩ} {G : ℝ≥0 → Ω → ℝ}
    (hG : IsStronglyProgressive 𝓕 G) :
    Measurable (fun q : ℝ × Ω => G q.1.toNNReal q.2) := by
  refine measurable_of_tendsto_metrizable (fun N : ℕ => meas_min hG N) ?_
  rw [tendsto_pi_nhds]; intro q
  apply tendsto_atTop_of_eventually_const (i₀ := ⌈q.1.toNNReal⌉₊)
  intro N hN
  have : q.1.toNNReal ≤ (N : ℝ≥0) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  simp only [min_eq_left this]

lemma ae_zero_of_littleO (ψ : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) (hψm : Measurable ψ) (C : ℝ)
    (hψb : ∀ s, ‖ψ s‖ ≤ C) (hψ0 : ∀ s, ψ s ≤ 0)
    (hloc : ∀ x ∈ Set.Ico 0 T,
      (fun ε => ∫ s in Set.Icc x (x + ε), ψ s) =o[𝓝[>] 0] (fun ε => ε)) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ψ s = 0 := by
  have hion : ∀ S : Set ℝ, volume S ≠ ⊤ → IntegrableOn ψ S := fun S hS =>
    Measure.integrableOn_of_bounded (M := C) hS hψm.aestronglyMeasurable
      (ae_of_all _ (fun s => hψb s))
  have hii : ∀ a b, IntervalIntegrable ψ volume a b := fun a b =>
    ⟨hion _ measure_Ioc_lt_top.ne, hion _ measure_Ioc_lt_top.ne⟩
  set F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ψ s with hF
  have hFc : Continuous F := intervalIntegral.continuous_primitive hii 0
  have hder : ∀ x ∈ Set.Ico 0 T, HasDerivWithinAt F 0 (Set.Ici x) x := by
    intro x hx
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_isLittleO]
    have htend : Tendsto (fun x' : ℝ => x' - x) (𝓝[>] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun x' : ℝ => x' - x) (𝓝 x) (𝓝 (x - x)) :=
          (continuous_id.sub continuous_const).tendsto x
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x' hx'
        exact sub_pos.2 (Set.mem_Ioi.1 hx')
    have h := (hloc x hx).comp_tendsto htend
    refine h.congr' ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    have hx'' : x ≤ x' := le_of_lt (Set.mem_Ioi.1 hx')
    simp only [Function.comp_apply, add_sub_cancel, smul_zero, sub_zero, hF]
    rw [intervalIntegral.integral_interval_sub_left (hii 0 x') (hii 0 x),
      intervalIntegral.integral_of_le hx'', integral_Icc_eq_integral_Ioc]
  have hconst := constant_of_has_deriv_right_zero hFc.continuousOn hder
  have hFT : F T = 0 := by
    rw [hconst T ⟨hT, le_rfl⟩]; simp [hF]
  have hIoc : ∫ s in Set.Ioc 0 T, (-ψ s) = 0 := by
    rw [integral_neg, ← intervalIntegral.integral_of_le hT]
    simpa [hF] using hFT
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun s => by simpa using hψ0 s)) (hion _ measure_Ioc_lt_top.ne).neg).1 hIoc
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hz
  filter_upwards [hz] with s hs
  simpa using hs

lemma deltaH_cont (cp : ControlProblem n k d) (h3 : Assumption3 cp) (v : Fin k → ℝ) :
    Continuous (fun z : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) ×
        (Fin n × Fin n → ℝ) => deltaH cp z.1 z.2.1 v z.2.2.1 z.2.2.2.1 (entriesMat z.2.2.2.2)) := by
  have c1 : Continuous (fun z : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) ×
        (Fin n × Fin n → ℝ) => z.1) := continuous_fst
  have c2 : Continuous (fun z : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) ×
        (Fin n × Fin n → ℝ) => z.2.1) := continuous_fst.comp continuous_snd
  have hlv := h3.l_cont.comp (c1.prodMk (continuous_const (y := v)))
  have hlu := h3.l_cont.comp (c1.prodMk c2)
  have hgv := h3.g_cont.comp (c1.prodMk (continuous_const (y := v)))
  have hgu := h3.g_cont.comp (c1.prodMk c2)
  have hsv := fun j => (h3.σ_cont j).comp (c1.prodMk (continuous_const (y := v)))
  have hsu := fun j => (h3.σ_cont j).comp (c1.prodMk c2)
  have hM : Continuous (fun z : (Fin n → ℝ) × (Fin k → ℝ) × (Fin n → ℝ) × (Fin d → Fin n → ℝ) ×
        (Fin n × Fin n → ℝ) => entriesMat z.2.2.2.2) := by
    unfold entriesMat
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (i, j)).comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
  simp only [Function.comp_def] at hlv hlu hgv hgu hsv hsu
  unfold deltaH ham
  fun_prop

lemma deltaH_prog (cp : ControlProblem n k d) (h3 : Assumption3 cp) (v : Fin k → ℝ)
    {𝓕 : Filtration ℝ≥0 mΩ} {y p : ℝ≥0 → Ω → Fin n → ℝ} {u : ℝ≥0 → Ω → Fin k → ℝ}
    {K : Fin d → ℝ≥0 → Ω → Fin n → ℝ} {Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hy : IsStronglyProgressive 𝓕 y) (hu : IsStronglyProgressive 𝓕 u)
    (hp : IsStronglyProgressive 𝓕 p) (hK : ∀ j, IsStronglyProgressive 𝓕 (K j))
    (hPm : IsStronglyProgressive 𝓕 (fun s ω => matEntries (Pm s ω))) :
    IsStronglyProgressive 𝓕
      (fun s ω => deltaH cp (y s ω) (u s ω) v (p s ω) (fun j => K j s ω) (Pm s ω)) := by
  intro i
  have hK' : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun q : Set.Iic i × Ω => fun j => K j q.1 q.2) := by
    have : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
        (fun q : Set.Iic i × Ω => fun j => K j q.1 q.2) :=
      @measurable_pi_lambda _ _ _ (Subtype.instMeasurableSpace.prod (𝓕 i)) _ _
        (fun j => (hK j i).measurable)
    exact this.stronglyMeasurable
  have h := (deltaH_cont cp h3 v).comp_stronglyMeasurable
    ((hy i).prodMk ((hu i).prodMk ((hp i).prodMk (hK'.prodMk (hPm i)))))
  convert h using 2 with q
  rfl

end Peng1990.SMP.Final

namespace Peng1990.SMP

theorem smp_main {Ω : Type*} [MeasurableSpace Ω] {n k d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (cp : ControlProblem n k d) (h3 : Assumption3 cp)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsStdBrownian P B)
    (y : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin k → ℝ)
    (hopt : IsOptimalPair cp (brownianFiltration hB) P B y u) :
    ∃ (p : ℝ≥0 → Ω → Fin n → ℝ) (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ)
      (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)
      (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ),
      L2F (brownianFiltration hB) P cp.T p ∧
      (∀ j, L2F (brownianFiltration hB) P cp.T (K j)) ∧
      L2F (brownianFiltration hB) P cp.T (fun s ω => matEntries (Pm s ω)) ∧
      (∀ j, L2F (brownianFiltration hB) P cp.T (fun s ω => matEntries (Q j s ω))) ∧
      (∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) ∧ (∀ j, ∀ t ≤ cp.T, ∀ ω, (Q j t ω).IsSymm) ∧
      SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K ∧
      SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q ∧
      ∀ v ∈ cp.U, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) cp.T)), ∀ᵐ ω ∂P,
        ham cp (y τ.toNNReal ω) (u τ.toNNReal ω) (p τ.toNNReal ω)
            (fun j => K j τ.toNNReal ω
              - Pm τ.toNNReal ω *ᵥ cp.σ j (y τ.toNNReal ω) (u τ.toNNReal ω))
          + (1 / 2 : ℝ) * Matrix.trace
              (sigmaSigmaT cp (y τ.toNNReal ω) (u τ.toNNReal ω) * Pm τ.toNNReal ω)
        ≤ ham cp (y τ.toNNReal ω) v (p τ.toNNReal ω)
            (fun j => K j τ.toNNReal ω
              - Pm τ.toNNReal ω *ᵥ cp.σ j (y τ.toNNReal ω) (u τ.toNNReal ω))
          + (1 / 2 : ℝ) * Matrix.trace (sigmaSigmaT cp (y τ.toNNReal ω) v * Pm τ.toNNReal ω) := by
  classical
  obtain ⟨hu, hy, hc, hopt'⟩ := hopt
  obtain ⟨p, K, h1⟩ := first_adjoint_exists hB h3 hu hy
  obtain ⟨Pm, Q, hPs, hQs, h2⟩ := second_adjoint_exists hB h3 hu hy h1
  refine ⟨p, K, Pm, Q, h1.1, h1.2.1, h2.1, h2.2.1, hPs, hQs, h1, h2, ?_⟩
  intro v hv
  have hyp : IsStronglyProgressive (brownianFiltration hB) y := hy.1
  set Δ : ℝ≥0 → Ω → ℝ := fun s ω =>
    deltaH cp (y s ω) (u s ω) v (p s ω) (fun j => K j s ω) (Pm s ω) with hΔ
  have hΔp : IsStronglyProgressive (brownianFiltration hB) Δ :=
    Final.deltaH_prog cp h3 v hyp hu.1 h1.1.1 (fun j => (h1.2.1 j).1) h2.1.1
  have hM : ∀ M : ℕ, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) cp.T)), ∀ᵐ ω ∂P,
      ¬ (-(M : ℝ) ≤ Δ τ.toNNReal ω ∧ Δ τ.toNNReal ω < 0) := by
    intro M
    set S : Set ℝ := Set.Ico (-(M : ℝ)) 0 with hS
    set D : Set (ℝ≥0 × Ω) := {q | Δ q.1 q.2 ∈ S} with hDdef
    have hind : ∀ s ω, D.indicator (fun _ => (1 : ℝ)) (s, ω)
        = S.indicator (fun _ => (1 : ℝ)) (Δ s ω) := by
      intro s ω
      by_cases h : Δ s ω ∈ S
      · rw [Set.indicator_of_mem (show (s, ω) ∈ D from h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (show (s, ω) ∉ D from h), Set.indicator_of_notMem h]
    have hD : ProgSet (brownianFiltration hB) D := by
      intro i
      have : Measurable[Subtype.instMeasurableSpace.prod (brownianFiltration hB i)]
          (fun q : Set.Iic i × Ω => S.indicator (fun _ => (1 : ℝ)) (Δ q.1 q.2)) :=
        (measurable_const.indicator measurableSet_Ico).comp (hΔp i).measurable
      simp only [hind]
      exact this.stronglyMeasurable
    set G : ℝ≥0 → Ω → ℝ := fun s ω => D.indicator (fun _ => (1 : ℝ)) (s, ω) * Δ s ω with hG
    have hGp : IsStronglyProgressive (brownianFiltration hB) G := fun i => (hD i).mul (hΔp i)
    have hGm := Final.meas_prog hGp
    have hG0 : ∀ s ω, G s ω ≤ 0 := by
      intro s ω
      simp only [hG, hind]
      by_cases h : Δ s ω ∈ S
      · rw [Set.indicator_of_mem h, one_mul]; exact le_of_lt h.2
      · rw [Set.indicator_of_notMem h, zero_mul]
    have hGb : ∀ s ω, ‖G s ω‖ ≤ (M : ℝ) := by
      intro s ω
      simp only [hG, hind, Real.norm_eq_abs]
      by_cases h : Δ s ω ∈ S
      · rw [Set.indicator_of_mem h, one_mul, abs_le]
        exact ⟨h.1, by linarith [h.2, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]⟩
      · rw [Set.indicator_of_notMem h, zero_mul, abs_zero]; exact Nat.cast_nonneg M
    set ψ : ℝ → ℝ := fun s => ∫ ω, G s.toNNReal ω ∂P with hψ
    have hψm : Measurable ψ :=
      (hGm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hψb : ∀ s, ‖ψ s‖ ≤ (M : ℝ) := fun s => by
      have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ (fun ω => hGb s.toNNReal ω))
      simpa using this
    have hψ0 : ∀ s, ψ s ≤ 0 := fun s => integral_nonpos (fun ω => hG0 _ _)
    have hloc : ∀ x ∈ Set.Ico (0 : ℝ) cp.T,
        (fun ε => ∫ s in Set.Icc x (x + ε), ψ s) =o[𝓝[>] 0] (fun ε => ε) := by
      intro x hx
      have hτ : x.toNNReal < cp.T := (Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2
      have hxx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx.1
      obtain ⟨xε, hxε, ho⟩ := spike_expansion hB h3 hu hy hc hv hD x.toNNReal hτ h1 h2 hPs
      rw [hxx] at ho
      refine IsBigO.trans_isLittleO (g := fun ε => cost cp P (xε ε) (perturb u D x.toNNReal ε v)
          - cost cp P y u - ∫ s in Set.Icc x (x + ε), ψ s) ?_ ho
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcε : cost cp P y u ≤ cost cp P (xε ε) (perturb u D x.toNNReal ε v) :=
        hopt' _ _ (hxε ε hε).1 (hxε ε hε).2.1 (hxε ε hε).2.2
      have hI : ∫ s in Set.Icc x (x + ε), ψ s ≤ 0 :=
        setIntegral_nonpos measurableSet_Icc (fun s _ => hψ0 s)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonpos hI,
        abs_of_nonneg (by linarith)]
      linarith
    have hz := Final.ae_zero_of_littleO ψ cp.T cp.T.2 hψm M hψb hψ0 hloc
    filter_upwards [hz] with s hs
    have hint : Integrable (fun ω => G s.toNNReal ω) P := by
      refine Integrable.mono' (integrable_const (M : ℝ)) ?_ (ae_of_all _ fun ω => hGb _ _)
      exact (hGm.comp measurable_prodMk_left).aestronglyMeasurable
    have h0 := (integral_eq_zero_iff_of_nonneg (f := fun ω => - G s.toNNReal ω)
      (fun ω => neg_nonneg.2 (hG0 _ _)) hint.neg).1
      (by rw [integral_neg]; exact neg_eq_zero.2 hs)
    filter_upwards [h0] with ω hω
    rintro ⟨hl, hr⟩
    have hmem : Δ s.toNNReal ω ∈ S := ⟨hl, hr⟩
    have : G s.toNNReal ω = Δ s.toNNReal ω := by
      simp only [hG, hind]; rw [Set.indicator_of_mem hmem, one_mul]
    simp only [Pi.zero_apply, neg_eq_zero] at hω
    linarith
  have key : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) cp.T)), ∀ᵐ ω ∂P,
      0 ≤ Δ τ.toNNReal ω := by
    filter_upwards [ae_all_iff.2 hM] with τ hτ
    filter_upwards [ae_all_iff.2 hτ] with ω hω
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_ge (-(Δ τ.toNNReal ω))
    exact hω N ⟨by linarith, hneg⟩
  filter_upwards [key, ae_restrict_mem measurableSet_Icc] with τ hτ hτmem
  filter_upwards [hτ] with ω hω
  have hsym : (Pm τ.toNNReal ω).IsSymm :=
    hPs _ (Real.toNNReal_le_iff_le_coe.2 hτmem.2) ω
  have h := Final.alg cp (y τ.toNNReal ω) (u τ.toNNReal ω) v (p τ.toNNReal ω)
    (fun j => K j τ.toNNReal ω) (Pm τ.toNNReal ω) hsym
  beta_reduce at h
  have hω' : 0 ≤ deltaH cp (y τ.toNNReal ω) (u τ.toNNReal ω) v (p τ.toNNReal ω)
    (fun j => K j τ.toNNReal ω) (Pm τ.toNNReal ω) := hω
  linarith

end Peng1990.SMP
end

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem solution {Ω : Type*} [MeasurableSpace Ω] {n k d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (cp : ControlProblem n k d) (h3 : Assumption3 cp)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsStdBrownian P B)
    (y : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin k → ℝ)
    (hopt : IsOptimalPair cp (brownianFiltration hB) P B y u) :
    ∃ (p : ℝ≥0 → Ω → Fin n → ℝ) (K : Fin d → ℝ≥0 → Ω → Fin n → ℝ)
      (Pm : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)
      (Q : Fin d → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ),
      L2F (brownianFiltration hB) P cp.T p ∧
      (∀ j, L2F (brownianFiltration hB) P cp.T (K j)) ∧
      L2F (brownianFiltration hB) P cp.T (fun s ω => matEntries (Pm s ω)) ∧
      (∀ j, L2F (brownianFiltration hB) P cp.T (fun s ω => matEntries (Q j s ω))) ∧
      (∀ t ≤ cp.T, ∀ ω, (Pm t ω).IsSymm) ∧ (∀ j, ∀ t ≤ cp.T, ∀ ω, (Q j t ω).IsSymm) ∧
      SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K ∧
      SolvesSecondAdjoint cp (brownianFiltration hB) P B y u p K Pm Q ∧
      ∀ v ∈ cp.U, ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) cp.T)), ∀ᵐ ω ∂P,
        ham cp (y τ.toNNReal ω) (u τ.toNNReal ω) (p τ.toNNReal ω)
            (fun j => K j τ.toNNReal ω
              - Pm τ.toNNReal ω *ᵥ cp.σ j (y τ.toNNReal ω) (u τ.toNNReal ω))
          + (1 / 2 : ℝ) * Matrix.trace
              (sigmaSigmaT cp (y τ.toNNReal ω) (u τ.toNNReal ω) * Pm τ.toNNReal ω)
        ≤ ham cp (y τ.toNNReal ω) v (p τ.toNNReal ω)
            (fun j => K j τ.toNNReal ω
              - Pm τ.toNNReal ω *ᵥ cp.σ j (y τ.toNNReal ω) (u τ.toNNReal ω))
          + (1 / 2 : ℝ) * Matrix.trace (sigmaSigmaT cp (y τ.toNNReal ω) v * Pm τ.toNNReal ω) := by
  apply Peng1990.SMP.smp_main <;> assumption

