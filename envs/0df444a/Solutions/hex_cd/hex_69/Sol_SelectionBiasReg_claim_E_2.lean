-- Prove2me | solution 1 for SelectionBiasReg.claim_E_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:41:44.948804+00:00
-- url     : https://prove2.me/submissions/b080a5b5-fcaa-4a56-a7e5-a1e70bac1c7d

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma unifLaw_isProb : IsProbabilityMeasure unifLaw := by
  refine ⟨?_⟩
  rw [unifLaw, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

private lemma unifLaw_indicator_integral {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u, (if u ≤ c then (1 : ℝ) else 0) ∂unifLaw = c := by
  have hind : (fun u : ℝ => if u ≤ c then (1 : ℝ) else 0) =
      (Set.Iic c).indicator (fun _ => (1 : ℝ)) := by
    ext u; simp [Set.indicator_apply]
  rw [hind, unifLaw, setIntegral_indicator measurableSet_Iic, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real_def]
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 1 = Set.Ioo 0 1 := by
      ext u; simp; intro _ h; exact h.le
    rw [hinter, Real.volume_Ioo]
    norm_num
  · have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_le_of_lt h2 hc_lt⟩, h2⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0]

private lemma measurable_ipwD {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : Rd d → ℝ → ℝ) (hs : IsSelector s) (β : Rd d)
    {X : Ω → Rd d} (hX : Measurable X) {ξ U : Ω → ℝ} (hξ : Measurable ξ) (hU : Measurable U) :
    Measurable (ipwD s β X ξ U) := by
  have hY : Measurable (ipwY β X ξ) := (hX.inner measurable_const).add hξ
  have hsXY : Measurable (fun ω => s (X ω) (ipwY β X ξ ω)) :=
    hs.1.comp (hX.prodMk hY)
  have hset : MeasurableSet {ω | U ω ≤ s (X ω) (ipwY β X ξ ω)} :=
    measurableSet_le hU hsXY
  exact Measurable.ite hset measurable_const measurable_const

private lemma integral_ipwD_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ)
    (s : Rd d → ℝ → ℝ) (β : Rd d) (hdraw : IPWDraw P X ξ U) (hs : IsSelector s)
    (g : Rd d × ℝ → ℝ) (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω => g (X ω, ξ ω)) P) :
    ∫ ω, ipwD s β X ξ U ω * g (X ω, ξ ω) ∂P =
      ∫ ω, s (X ω) (ipwY β X ξ ω) * g (X ω, ξ ω) ∂P := by
  have : IsProbabilityMeasure unifLaw := unifLaw_isProb
  let Z : Ω → Rd d × ℝ := fun ω => (X ω, ξ ω)
  have hZ : Measurable Z := hdraw.measurable_X.prodMk hdraw.measurable_ξ
  let μZ : Measure (Rd d × ℝ) := P.map Z
  have : IsProbabilityMeasure μZ := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have h_prod : P.map (fun ω => (Z ω, U ω)) = μZ.prod unifLaw := by
    rw [hdraw.indep_U.map_prod_eq_prod_map_map hZ.aemeasurable hdraw.measurable_U.aemeasurable, hdraw.law_U]
  let φ : (Rd d × ℝ) × ℝ → ℝ :=
    fun q => (if q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2) then 1 else 0) * g q.1
  have hφ_meas : Measurable φ := by
    have h1 : Measurable (fun q : (Rd d × ℝ) × ℝ => s q.1.1 (inner ℝ q.1.1 β + q.1.2)) :=
      hs.1.comp (measurable_fst.fst.prodMk ((measurable_fst.fst.inner measurable_const).add measurable_fst.snd))
    have hset : MeasurableSet {q : (Rd d × ℝ) × ℝ | q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2)} :=
      measurableSet_le measurable_snd h1
    exact (Measurable.ite hset measurable_const measurable_const).mul (hg_meas.comp measurable_fst)
  have hg_μZ : Integrable g μZ :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hZ.aemeasurable).mpr hg_int
  have hφ_int : Integrable φ (μZ.prod unifLaw) := by
    refine Integrable.mono' (hg_μZ.norm.comp_fst (ν := unifLaw)) hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    simp only [φ, Real.norm_eq_abs, abs_mul]
    have h01 : |(if q.2 ≤ s q.1.1 (inner ℝ q.1.1 β + q.1.2) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    simpa [one_mul] using mul_le_mul_of_nonneg_right h01 (abs_nonneg (g q.1))
  have hLHS : ∫ ω, ipwD s β X ξ U ω * g (X ω, ξ ω) ∂P = ∫ q, φ q ∂(μZ.prod unifLaw) := by
    rw [← h_prod, integral_map (hZ.prodMk hdraw.measurable_U).aemeasurable hφ_meas.aestronglyMeasurable]
    rfl
  rw [hLHS, integral_prod _ hφ_int]
  have h_inner : ∀ p : Rd d × ℝ,
      ∫ u, φ (p, u) ∂unifLaw = s p.1 (inner ℝ p.1 β + p.2) * g p := by
    intro p
    simp only [φ]
    rw [integral_mul_const]
    have h_s := hs.2 p.1 (inner ℝ p.1 β + p.2)
    rw [unifLaw_indicator_integral h_s.1 h_s.2]
  simp_rw [h_inner]
  have h_rhs_meas : Measurable (fun p : Rd d × ℝ => s p.1 (inner ℝ p.1 β + p.2) * g p) :=
    (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd))).mul hg_meas
  rw [integral_map hZ.aemeasurable h_rhs_meas.aestronglyMeasurable]
  simp only [Z, ipwY]

private lemma sel_mul_exp_le {α c u : ℝ} (hα : 0 < α) (hαc : α ≤ c) :
    c * Real.exp (u / c) ≤ α * Real.exp (u / α) + (c - α) := by
  have hc : 0 < c := lt_of_lt_of_le hα hαc
  have hw1 : 0 ≤ α / c := div_nonneg hα.le hc.le
  have hw2 : 0 ≤ 1 - α / c := sub_nonneg.mpr ((div_le_one hc).mpr hαc)
  have hsum : α / c + (1 - α / c) = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (u / α)) (Set.mem_univ 0) hw1 hw2 hsum
  have harg : (α / c) • (u / α) + (1 - α / c) • (0 : ℝ) = u / c := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp [hα.ne', hc.ne']
  rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hc.le
  have hlhs : c * (α / c * Real.exp (u / α) + (1 - α / c)) = α * Real.exp (u / α) + (c - α) := by
    field_simp [hc.ne']
  linarith

private lemma exp_abs_le_exp_add_exp {a r : ℝ} (ha : |a| ≤ |r|) :
    Real.exp a ≤ Real.exp r + Real.exp (-r) := by
  have h1 : a ≤ |r| := le_trans (le_abs_self a) ha
  have h2 : Real.exp a ≤ Real.exp |r| := Real.exp_le_exp.mpr h1
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr] at h2
    linarith [Real.exp_pos (-r)]
  · rw [abs_of_nonpos hr] at h2
    linarith [Real.exp_pos r]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α σ L : NNReal)
    (hdraw : IPWDraw P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P ξ)
    (h5 : Assumption5 P X) (h6 : Assumption6 s α) (h7 : HasSubgaussianMGF ξ (σ ^ 2) P)
    (h8 : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) :
    (HasSubgaussianMGF (fun ω => ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) (σ ^ 2 / α ^ 2)
        (P[|{ω | ipwD s β X ξ U ω = 1}]) ∧
      ∫ ω, ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω) ∂(P[|{ω | ipwD s β X ξ U ω = 1}]) = 0) ∧
    ∀ u : Rd d, ‖u‖ = 1 →
      ∫ ω, inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) ∂P = 0 ∧
      HasSubgaussianMGF (fun ω => inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))
        (L ^ 2 * σ ^ 2 / α ^ 2) P := by
  let _ := h5
  have hα : 0 < (α : ℝ) := h6.1
  have hs_lower : ∀ x y, (α : ℝ) ≤ s x y := h6.2
  have hs_upper : ∀ x y, s x y ≤ 1 := fun x y => (hs.2 x y).2
  have hs_pos : ∀ x y, 0 < s x y := fun x y => lt_of_lt_of_le hα (hs_lower x y)
  have hs_ne : ∀ x y, s x y ≠ 0 := fun x y => (hs_pos x y).ne'
  have hα1 : (α : ℝ) ≤ 1 := le_trans (hs_lower 0 0) (hs_upper 0 0)
  have hmeas_X := hdraw.measurable_X
  have hmeas_ξ := hdraw.measurable_ξ
  have hmeas_U := hdraw.measurable_U
  have hmeas_Y : Measurable (ipwY β X ξ) := (hmeas_X.inner measurable_const).add hmeas_ξ
  have hmeas_D : Measurable (ipwD s β X ξ U) := measurable_ipwD s hs β hmeas_X hmeas_ξ hmeas_U
  have hmeas_s : Measurable (fun ω => s (X ω) (ipwY β X ξ ω)) :=
    hs.1.comp (hmeas_X.prodMk hmeas_Y)
  have hint_ξ : Integrable ξ P := h4.1.integrable one_le_two
  let E : Set Ω := {ω | ipwD s β X ξ U ω = 1}
  have hE_meas : MeasurableSet E := hmeas_D (measurableSet_singleton 1)
  have h_ind_E : ∀ (f : Ω → ℝ) (ω : Ω), E.indicator f ω = ipwD s β X ξ U ω * f ω := by
    intro f ω
    by_cases hω : ω ∈ E
    · have hD1 : ipwD s β X ξ U ω = 1 := hω
      rw [Set.indicator_of_mem hω, hD1, one_mul]
    · have hD0 : ipwD s β X ξ U ω = 0 := by
        simp only [E, Set.mem_ofPred_eq, ipwD] at hω ⊢
        split_ifs at hω ⊢ with hle
        · exact absurd rfl hω
        · rfl
      rw [Set.indicator_of_notMem hω, hD0, zero_mul]
  have hPE_real : P.real E = ∫ ω, s (X ω) (ipwY β X ξ ω) ∂P := by
    have h1 : P.real E = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
      rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : (fun ω => E.indicator (fun _ => (1 : ℝ)) ω) = fun ω => ipwD s β X ξ U ω * 1 :=
      funext (h_ind_E _)
    rw [h1, h2, integral_ipwD_mul P X ξ U s β hdraw hs (fun _ => 1) measurable_const (integrable_const 1)]
    simp
  have hPE_ge_α : (α : ℝ) ≤ P.real E := by
    rw [hPE_real]
    have hint_s : Integrable (fun ω => s (X ω) (ipwY β X ξ ω)) P :=
      Integrable.mono' (integrable_const 1) hmeas_s.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (hs_pos _ _).le]
          exact hs_upper _ _)
    calc (α : ℝ) = ∫ _ : Ω, (α : ℝ) ∂P := by simp
      _ ≤ ∫ ω, s (X ω) (ipwY β X ξ ω) ∂P :=
        integral_mono (integrable_const _) hint_s (fun ω => hs_lower _ _)
  have hPE_pos : 0 < P.real E := lt_of_lt_of_le hα hPE_ge_α
  have hPE_ne_zero : P E ≠ 0 := by
    intro h0
    have : P.real E = 0 := by simp [Measure.real_def, h0]
    linarith
  have hcond_inv : ((P E)⁻¹).toReal = (P.real E)⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.real_def]
  have hint_exp_abs_dom : ∀ c : ℝ,
      Integrable (fun ω => Real.exp (c * ξ ω) + Real.exp (-c * ξ ω)) P := fun c =>
    (h7.integrable_exp_mul c).add (by simpa [neg_mul] using h7.integrable_exp_mul (-c))
  have h_subg1 : HasSubgaussianMGF (fun ω => ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))
      (σ ^ 2 / α ^ 2) (P[|E]) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have hm : Measurable (fun ω => Real.exp (t * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))) :=
        (((hmeas_D.mul hmeas_ξ).div hmeas_s).const_mul t).exp
      have hint_P : Integrable (fun ω => Real.exp (t * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))) P := by
        refine Integrable.mono' (hint_exp_abs_dom (|t| / (α : ℝ))) hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa [neg_mul] using exp_abs_le_exp_add_exp (r := (|t| / (α : ℝ)) * ξ ω) (by
          have hD_le : |ipwD s β X ξ U ω| ≤ 1 := by simp only [ipwD]; split_ifs <;> norm_num
          have hdiv : |ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)| ≤ |ξ ω| / (α : ℝ) := by
            rw [abs_div, abs_mul, abs_of_pos (hs_pos _ _)]
            have hnum : |ipwD s β X ξ U ω| * |ξ ω| ≤ |ξ ω| := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right hD_le (abs_nonneg (ξ ω))
            exact div_le_div₀ (abs_nonneg _) hnum hα (hs_lower _ _)
          calc |t * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))|
              = |t| * |ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)| := abs_mul _ _
            _ ≤ |t| * (|ξ ω| / (α : ℝ)) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
            _ = |(|t| / (α : ℝ)) * ξ ω| := by
                rw [abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hα.le)]; ring)
      exact (hint_P.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr hPE_ne_zero)
    · rw [mgf, ProbabilityTheory.cond, integral_smul_measure, hcond_inv, smul_eq_mul]
      let g₁ : Rd d × ℝ → ℝ := fun p => Real.exp (t * p.2 / s p.1 (inner ℝ p.1 β + p.2))
      have hg₁_meas : Measurable g₁ :=
        (((measurable_snd.const_mul t).div
          (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd))))).exp
      have hg₁_int : Integrable (fun ω => g₁ (X ω, ξ ω)) P := by
        refine Integrable.mono' (hint_exp_abs_dom (|t| / (α : ℝ)))
          (hg₁_meas.comp (hmeas_X.prodMk hmeas_ξ)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa [neg_mul] using exp_abs_le_exp_add_exp (r := (|t| / (α : ℝ)) * ξ ω) (by
          have hdiv : |t * ξ ω / s (X ω) (inner ℝ (X ω) β + ξ ω)| ≤ |t| * |ξ ω| / (α : ℝ) := by
            rw [abs_div, abs_mul, abs_of_pos (hs_pos _ _)]
            exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hα (hs_lower _ _)
          calc |t * ξ ω / s (X ω) (inner ℝ (X ω) β + ξ ω)|
              ≤ |t| * |ξ ω| / (α : ℝ) := hdiv
            _ = |(|t| / (α : ℝ)) * ξ ω| := by
                rw [abs_mul, abs_of_nonneg (div_nonneg (abs_nonneg _) hα.le)]; ring)
      have hind_eq : (fun ω => E.indicator (fun ω => Real.exp (t * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))) ω) =
          fun ω => ipwD s β X ξ U ω * g₁ (X ω, ξ ω) := by
        ext ω
        rw [h_ind_E]
        by_cases hω : ω ∈ E
        · have hD1 : ipwD s β X ξ U ω = 1 := hω
          simp [g₁, ipwY, hD1, mul_div_assoc]
        · have hD0 : ipwD s β X ξ U ω = 0 := by
            simp only [E, Set.mem_ofPred_eq, ipwD] at hω ⊢
            split_ifs at hω ⊢ with hle
            · exact absurd rfl hω
            · rfl
          simp [hD0]
      have h_set_eq : ∫ ω in E, Real.exp (t * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))) ∂P =
          ∫ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ∂P := by
        rw [← integral_indicator hE_meas, hind_eq]
        exact integral_ipwD_mul P X ξ U s β hdraw hs g₁ hg₁_meas hg₁_int
      rw [h_set_eq]
      have hint_s : Integrable (fun ω => s (X ω) (ipwY β X ξ ω)) P :=
        Integrable.mono' (integrable_const 1) hmeas_s.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_of_nonneg (hs_pos _ _).le]
            exact hs_upper _ _)
      have hint_sg₁ : Integrable (fun ω => s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω)) P := by
        refine Integrable.mono' hg₁_int (hmeas_s.mul (hg₁_meas.comp (hmeas_X.prodMk hmeas_ξ))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hs_pos _ _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (hs_upper _ _)
      have hint_α_exp : Integrable (fun ω => (α : ℝ) * Real.exp ((t / α) * ξ ω)) P :=
        (h7.integrable_exp_mul (t / α)).const_mul _
      have hint_s_sub : Integrable (fun ω => s (X ω) (ipwY β X ξ ω) - α) P :=
        hint_s.sub (integrable_const _)
      have hint_rhs : Integrable (fun ω => (α : ℝ) * Real.exp ((t / α) * ξ ω) + (s (X ω) (ipwY β X ξ ω) - α)) P :=
        hint_α_exp.add hint_s_sub
      have hpt : ∀ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ≤
          (α : ℝ) * Real.exp ((t / α) * ξ ω) + (s (X ω) (ipwY β X ξ ω) - α) := by
        intro ω
        have hle := sel_mul_exp_le hα (hs_lower (X ω) (ipwY β X ξ ω)) (u := t * ξ ω)
        simpa [g₁, ipwY, mul_div_assoc, div_mul_eq_mul_div] using hle
      have hint_le : ∫ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ∂P ≤
          (α : ℝ) * mgf ξ P (t / α) + (P.real E - α) := by
        have h1 := integral_mono hint_sg₁ hint_rhs hpt
        have h2 : ∫ ω, (α : ℝ) * Real.exp ((t / α) * ξ ω) + (s (X ω) (ipwY β X ξ ω) - α) ∂P =
            (α : ℝ) * mgf ξ P (t / α) + (P.real E - α) := by
          rw [integral_add hint_α_exp hint_s_sub,
              integral_const_mul, integral_sub hint_s (integrable_const (α : ℝ)), integral_const,
              smul_eq_mul]
          simp [Measure.real_def, ← hPE_real, mgf]
        linarith
      let M : ℝ := Real.exp (((σ ^ 2 / α ^ 2 : NNReal) : ℝ) * t ^ 2 / 2)
      have hM_ge_one : 1 ≤ M := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        positivity
      have hmgf_le : mgf ξ P (t / α) ≤ M := by
        have h := h7.mgf_le (t / α)
        have hpow : ((σ ^ 2 : NNReal) : ℝ) * (t / α) ^ 2 / 2 =
            ((σ ^ 2 / α ^ 2 : NNReal) : ℝ) * t ^ 2 / 2 := by
          push_cast; ring
        rwa [hpow] at h
      have hPE_sub : (P.real E - α) ≤ (P.real E - α) * M :=
        le_mul_of_one_le_right (sub_nonneg.mpr hPE_ge_α) hM_ge_one
      have hnum : ∫ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ∂P ≤ P.real E * M := by
        calc ∫ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ∂P
            ≤ (α : ℝ) * mgf ξ P (t / α) + (P.real E - α) := hint_le
          _ ≤ (α : ℝ) * M + (P.real E - α) * M := by
              gcongr
          _ = P.real E * M := by ring
      calc (P.real E)⁻¹ * ∫ ω, s (X ω) (ipwY β X ξ ω) * g₁ (X ω, ξ ω) ∂P
          ≤ (P.real E)⁻¹ * (P.real E * M) :=
            mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hPE_pos.le)
        _ = M := by field_simp [hPE_pos.ne']
  have h_mean1 : ∫ ω, ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω) ∂(P[|E]) = 0 := by
    rw [ProbabilityTheory.cond, integral_smul_measure, hcond_inv, smul_eq_mul]
    let g₂ : Rd d × ℝ → ℝ := fun p => p.2 / s p.1 (inner ℝ p.1 β + p.2)
    have hg₂_meas : Measurable g₂ :=
      measurable_snd.div (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd)))
    have hg₂_int : Integrable (fun ω => g₂ (X ω, ξ ω)) P := by
      refine Integrable.mono' (hint_ξ.norm.const_mul (α : ℝ)⁻¹)
        (hg₂_meas.comp (hmeas_X.prodMk hmeas_ξ)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [g₂, Real.norm_eq_abs, abs_div, abs_of_pos (hs_pos _ _), ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hα (hs_lower _ _)
    have hind_eq : (fun ω => E.indicator (fun ω => ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) ω) =
        fun ω => ipwD s β X ξ U ω * g₂ (X ω, ξ ω) := by
      ext ω
      rw [h_ind_E]
      by_cases hω : ω ∈ E
      · have hD1 : ipwD s β X ξ U ω = 1 := hω
        simp [g₂, ipwY, hD1]
      · have hD0 : ipwD s β X ξ U ω = 0 := by
          simp only [E, Set.mem_ofPred_eq, ipwD] at hω ⊢
          split_ifs at hω ⊢ with hle
          · exact absurd rfl hω
          · rfl
        simp [hD0]
    have h_set_eq : ∫ ω in E, ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω) ∂P =
        ∫ ω, s (X ω) (ipwY β X ξ ω) * g₂ (X ω, ξ ω) ∂P := by
      rw [← integral_indicator hE_meas, hind_eq]
      exact integral_ipwD_mul P X ξ U s β hdraw hs g₂ hg₂_meas hg₂_int
    have h_simp : (fun ω => s (X ω) (ipwY β X ξ ω) * g₂ (X ω, ξ ω)) = ξ := by
      ext ω
      simp only [g₂, ipwY]
      exact mul_div_cancel₀ _ (hs_ne _ _)
    rw [h_set_eq, h_simp, h4.2.1, mul_zero]
  refine ⟨⟨h_subg1, h_mean1⟩, fun u hu => ?_⟩
  have hmeas_uX : Measurable (fun ω => inner ℝ u (X ω)) := measurable_const.inner hmeas_X
  have hint_uX : Integrable (fun ω => inner ℝ u (X ω)) P := by
    refine Integrable.mono' (integrable_const (L : ℝ)) hmeas_uX.aestronglyMeasurable ?_
    filter_upwards [h8] with ω hXL
    rw [Real.norm_eq_abs]
    calc |inner ℝ u (X ω)| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
      _ = ‖X ω‖ := by rw [hu, one_mul]
      _ ≤ (L : ℝ) := hXL
  have h_indep_uX_ξ : IndepFun (fun ω => inner ℝ u (X ω)) ξ P :=
    hdraw.indep_X_ξ.comp (measurable_const.inner measurable_id) measurable_id
  let g_u : Rd d × ℝ → ℝ := fun p => inner ℝ u p.1 * p.2 / s p.1 (inner ℝ p.1 β + p.2)
  have hg_u_meas : Measurable g_u :=
    ((measurable_const.inner measurable_fst).mul measurable_snd).div
      (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd)))
  have hg_u_int : Integrable (fun ω => g_u (X ω, ξ ω)) P := by
    refine Integrable.mono' (hint_ξ.norm.const_mul ((L : ℝ) / (α : ℝ)))
      (hg_u_meas.comp (hmeas_X.prodMk hmeas_ξ)).aestronglyMeasurable ?_
    filter_upwards [h8] with ω hXL
    have hinner : |inner ℝ u (X ω)| ≤ (L : ℝ) := by
      calc |inner ℝ u (X ω)| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
        _ = ‖X ω‖ := by rw [hu, one_mul]
        _ ≤ (L : ℝ) := hXL
    simp only [g_u, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hs_pos _ _)]
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (NNReal.coe_nonneg L) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hinner (abs_nonneg _)) hα (hs_lower _ _)
  have h_mean_u : ∫ ω, inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)) ∂P = 0 := by
    have h_rew : (fun ω => inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))) =
        fun ω => ipwD s β X ξ U ω * g_u (X ω, ξ ω) := by
      ext ω; simp [g_u, ipwY]; ring
    rw [h_rew, integral_ipwD_mul P X ξ U s β hdraw hs g_u hg_u_meas hg_u_int]
    have h_simp : (fun ω => s (X ω) (ipwY β X ξ ω) * g_u (X ω, ξ ω)) =
        (fun ω => inner ℝ u (X ω)) * ξ := by
      ext ω; simp only [Pi.mul_apply, g_u, ipwY]; exact mul_div_cancel₀ _ (hs_ne _ _)
    rw [h_simp]
    exact (h_indep_uX_ξ.integral_mul_eq_mul_integral hint_uX.aestronglyMeasurable
      hint_ξ.aestronglyMeasurable).trans (by rw [h4.2.1, mul_zero])
  refine ⟨h_mean_u, fun t => ?_, fun t => ?_⟩
  · have hm : Measurable (fun ω => Real.exp (t * (inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))))) :=
      ((hmeas_uX.mul ((hmeas_D.mul hmeas_ξ).div hmeas_s)).const_mul t).exp
    refine Integrable.mono' (hint_exp_abs_dom (|t| * (L : ℝ) / (α : ℝ))) hm.aestronglyMeasurable ?_
    filter_upwards [h8] with ω hXL
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_mul] using exp_abs_le_exp_add_exp (r := (|t| * (L : ℝ) / (α : ℝ)) * ξ ω) (by
      have hD_le : |ipwD s β X ξ U ω| ≤ 1 := by simp only [ipwD]; split_ifs <;> norm_num
      have hinner : |inner ℝ u (X ω)| ≤ (L : ℝ) := by
        calc |inner ℝ u (X ω)| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
          _ = ‖X ω‖ := by rw [hu, one_mul]
          _ ≤ (L : ℝ) := hXL
      have hdiv : |inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))| ≤
          (L : ℝ) * |ξ ω| / (α : ℝ) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (hs_pos _ _)]
        have htail : |ipwD s β X ξ U ω| * |ξ ω| / s (X ω) (ipwY β X ξ ω) ≤ |ξ ω| / (α : ℝ) := by
          have hnum : |ipwD s β X ξ U ω| * |ξ ω| ≤ |ξ ω| := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hD_le (abs_nonneg (ξ ω))
          exact div_le_div₀ (abs_nonneg _) hnum hα (hs_lower _ _)
        calc |inner ℝ u (X ω)| * (|ipwD s β X ξ U ω| * |ξ ω| / s (X ω) (ipwY β X ξ ω))
            ≤ (L : ℝ) * (|ξ ω| / (α : ℝ)) :=
              mul_le_mul hinner htail (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hs_pos _ _).le)
                (NNReal.coe_nonneg L)
          _ = (L : ℝ) * |ξ ω| / (α : ℝ) := mul_div_assoc' _ _ _
      calc |t * (inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω)))|
          = |t| * |inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))| := abs_mul _ _
        _ ≤ |t| * ((L : ℝ) * |ξ ω| / (α : ℝ)) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        _ = |(|t| * (L : ℝ) / (α : ℝ)) * ξ ω| := by
            simp only [abs_mul, abs_div, abs_abs, abs_of_nonneg (NNReal.coe_nonneg L), abs_of_pos hα]
            ring)
  · rw [mgf]
    let g₃ : Rd d × ℝ → ℝ := fun p => Real.exp (t * inner ℝ u p.1 * p.2 / s p.1 (inner ℝ p.1 β + p.2))
    have hg₃_meas : Measurable g₃ :=
      ((((measurable_const.inner measurable_fst).const_mul t).mul measurable_snd).div
        (hs.1.comp (measurable_fst.prodMk ((measurable_fst.inner measurable_const).add measurable_snd)))).exp
    have hg₃_int : Integrable (fun ω => g₃ (X ω, ξ ω)) P := by
      refine Integrable.mono' (hint_exp_abs_dom (|t| * (L : ℝ) / (α : ℝ)))
        (hg₃_meas.comp (hmeas_X.prodMk hmeas_ξ)).aestronglyMeasurable ?_
      filter_upwards [h8] with ω hXL
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [neg_mul] using exp_abs_le_exp_add_exp (r := (|t| * (L : ℝ) / (α : ℝ)) * ξ ω) (by
        have hinner : |inner ℝ u (X ω)| ≤ (L : ℝ) := by
          calc |inner ℝ u (X ω)| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
            _ = ‖X ω‖ := by rw [hu, one_mul]
            _ ≤ (L : ℝ) := hXL
        calc |t * inner ℝ u (X ω) * ξ ω / s (X ω) (inner ℝ (X ω) β + ξ ω)|
            = |t| * |inner ℝ u (X ω)| * |ξ ω| / s (X ω) (inner ℝ (X ω) β + ξ ω) := by
              rw [abs_div, abs_mul, abs_mul, abs_of_pos (hs_pos _ _)]
          _ ≤ |t| * (L : ℝ) * |ξ ω| / (α : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinner (abs_nonneg _)) (abs_nonneg _)) hα (hs_lower _ _)
          _ = |(|t| * (L : ℝ) / (α : ℝ)) * ξ ω| := by
              simp only [abs_mul, abs_div, abs_abs, abs_of_nonneg (NNReal.coe_nonneg L), abs_of_pos hα]
              ring)
    have h_exp_split : (fun ω => Real.exp (t * (inner ℝ u (X ω) * (ipwD s β X ξ U ω * ξ ω / s (X ω) (ipwY β X ξ ω))))) =
        fun ω => (1 - ipwD s β X ξ U ω * 1) + ipwD s β X ξ U ω * g₃ (X ω, ξ ω) := by
      ext ω
      by_cases hD : ipwD s β X ξ U ω = 1
      · simp [g₃, ipwY, hD]; ring_nf
      · have hD0 : ipwD s β X ξ U ω = 0 := by
          simp only [ipwD] at hD ⊢
          split_ifs at hD ⊢ with hle
          · exact absurd rfl hD
          · rfl
        simp [hD0]
    have hint_D1 : Integrable (fun ω => ipwD s β X ξ U ω * 1) P := by
      refine Integrable.mono' (integrable_const 1) (hmeas_D.mul measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [mul_one, Real.norm_eq_abs, ipwD]
      split_ifs <;> norm_num
    have hint_Dg₃ : Integrable (fun ω => ipwD s β X ξ U ω * g₃ (X ω, ξ ω)) P := by
      refine Integrable.mono' hg₃_int (hmeas_D.mul (hg₃_meas.comp (hmeas_X.prodMk hmeas_ξ))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hD_le : |ipwD s β X ξ U ω| ≤ 1 := by simp only [ipwD]; split_ifs <;> norm_num
      exact mul_le_of_le_one_left (Real.exp_pos _).le hD_le
    have hint_sub : Integrable (fun ω => 1 - ipwD s β X ξ U ω * 1) P := (integrable_const 1).sub hint_D1
    rw [h_exp_split, integral_add hint_sub hint_Dg₃,
        integral_sub (integrable_const 1) hint_D1, integral_const, smul_eq_mul,
        integral_ipwD_mul P X ξ U s β hdraw hs (fun _ => 1) measurable_const (integrable_const 1),
        integral_ipwD_mul P X ξ U s β hdraw hs g₃ hg₃_meas hg₃_int]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    have hint_s : Integrable (fun ω => s (X ω) (ipwY β X ξ ω)) P :=
      Integrable.mono' (integrable_const 1) hmeas_s.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (hs_pos _ _).le]
          exact hs_upper _ _)
    have hint_sg₃ : Integrable (fun ω => s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω)) P := by
      refine Integrable.mono' hg₃_int (hmeas_s.mul (hg₃_meas.comp (hmeas_X.prodMk hmeas_ξ))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hs_pos _ _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hs_upper _ _)
    have hint_exp_uXξ : Integrable (fun ω => Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) P := by
      have hm : Measurable (fun ω => Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) :=
        (((hmeas_uX.const_mul t).div_const α).mul hmeas_ξ).exp
      refine Integrable.mono' (hint_exp_abs_dom (|t| * (L : ℝ) / (α : ℝ))) hm.aestronglyMeasurable ?_
      filter_upwards [h8] with ω hXL
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [neg_mul] using exp_abs_le_exp_add_exp (r := (|t| * (L : ℝ) / (α : ℝ)) * ξ ω) (by
        have hinner : |inner ℝ u (X ω)| ≤ (L : ℝ) := by
          calc |inner ℝ u (X ω)| ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
            _ = ‖X ω‖ := by rw [hu, one_mul]
            _ ≤ (L : ℝ) := hXL
        calc |(t * inner ℝ u (X ω) / α) * ξ ω|
            = |t| * |inner ℝ u (X ω)| / (α : ℝ) * |ξ ω| := by
              rw [abs_mul, abs_div, abs_mul, abs_of_pos hα]
          _ ≤ |t| * (L : ℝ) / (α : ℝ) * |ξ ω| := by gcongr
          _ = |(|t| * (L : ℝ) / (α : ℝ)) * ξ ω| := by
              simp only [abs_mul, abs_div, abs_abs, abs_of_nonneg (NNReal.coe_nonneg L), abs_of_pos hα])
    have hint_one_sub_s : Integrable (fun ω => 1 - s (X ω) (ipwY β X ξ ω)) P :=
      (integrable_const 1).sub hint_s
    have hint_alpha_exp : Integrable (fun ω => (α : ℝ) * Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) P :=
      hint_exp_uXξ.const_mul _
    have h_step1 : (1 - ∫ ω, s (X ω) (ipwY β X ξ ω) * 1 ∂P) + ∫ ω, s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω) ∂P ≤
        (1 - (α : ℝ)) + (α : ℝ) * ∫ ω, Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P := by
      have h_int_eq : (1 - ∫ ω, s (X ω) (ipwY β X ξ ω) * 1 ∂P) + ∫ ω, s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω) ∂P =
          ∫ ω, (1 - s (X ω) (ipwY β X ξ ω)) + s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω) ∂P := by
        rw [integral_add hint_one_sub_s hint_sg₃,
            integral_sub (integrable_const 1) hint_s, integral_const, smul_eq_mul]
        simp [Measure.real_def]
      have h_rhs_eq : (1 - (α : ℝ)) + (α : ℝ) * ∫ ω, Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P =
          ∫ ω, (1 - (α : ℝ)) + (α : ℝ) * Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P := by
        rw [integral_add (integrable_const _) hint_alpha_exp,
            integral_const_mul, integral_const, smul_eq_mul]
        simp [Measure.real_def]
      rw [h_int_eq, h_rhs_eq]
      refine integral_mono (hint_one_sub_s.add hint_sg₃)
        ((integrable_const _).add hint_alpha_exp) fun ω => ?_
      have hle := sel_mul_exp_le hα (hs_lower (X ω) (ipwY β X ξ ω)) (u := t * inner ℝ u (X ω) * ξ ω)
      have h_g3 : s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω) ≤
          (α : ℝ) * Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) + (s (X ω) (ipwY β X ξ ω) - α) := by
        have h_eq1 : g₃ (X ω, ξ ω) = Real.exp ((t * inner ℝ u (X ω) * ξ ω) / s (X ω) (ipwY β X ξ ω)) := by
          simp only [g₃, ipwY]
        have h_eq2 : Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) =
            Real.exp ((t * inner ℝ u (X ω) * ξ ω) / α) := by ring_nf
        rw [h_eq1, h_eq2]
        exact hle
      linarith
    let M₂ : ℝ := Real.exp (((L ^ 2 * σ ^ 2 / α ^ 2 : NNReal) : ℝ) * t ^ 2 / 2)
    have hM₂_ge_one : 1 ≤ M₂ := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      positivity
    have h_exp_bound : ∫ ω, Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P ≤ M₂ := by
      have h_prod : P.map (fun ω => (X ω, ξ ω)) = (P.map X).prod (P.map ξ) :=
        hdraw.indep_X_ξ.map_prod_eq_prod_map_map hmeas_X.aemeasurable hmeas_ξ.aemeasurable
      have h_lint_ne_top : (∫⁻ ω, ENNReal.ofReal (Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) ∂P) ≠ ⊤ := by
        have h := hint_exp_uXξ.hasFiniteIntegral
        simp only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] at h
        exact h.ne
      have h_lint_eq : ENNReal.ofReal (∫ ω, Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P) =
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) ∂P := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
          hint_exp_uXξ.aestronglyMeasurable, ENNReal.ofReal_toReal h_lint_ne_top]
      have h_fn_meas : Measurable (fun p : Rd d × ℝ => ENNReal.ofReal (Real.exp ((t * inner ℝ u p.1 / α) * p.2))) :=
        ((((measurable_const.inner measurable_fst).const_mul t).div_const α).mul measurable_snd).exp.ennreal_ofReal
      have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hmeas_X.aemeasurable
      have h_ae_X : ∀ᵐ x ∂(P.map X), ‖x‖ ≤ (L : ℝ) := by
        rw [ae_map_iff hmeas_X.aemeasurable (measurableSet_le measurable_norm measurable_const)]
        exact h8
      have h_lint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) ∂P ≤
          ENNReal.ofReal M₂ := by
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω)) ∂P
            = ∫⁻ p, ENNReal.ofReal (Real.exp ((t * inner ℝ u p.1 / α) * p.2)) ∂(P.map (fun ω => (X ω, ξ ω))) := by
              rw [lintegral_map h_fn_meas (hmeas_X.prodMk hmeas_ξ)]
          _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp ((t * inner ℝ u x / α) * z)) ∂(P.map ξ) ∂(P.map X) := by
              rw [h_prod, lintegral_prod _ h_fn_meas.aemeasurable]
          _ ≤ ∫⁻ _x, ENNReal.ofReal M₂ ∂(P.map X) := by
              refine lintegral_mono_ae ?_
              filter_upwards [h_ae_X] with x hxL
              have h_inner_eq : ∫⁻ z, ENNReal.ofReal (Real.exp ((t * inner ℝ u x / α) * z)) ∂(P.map ξ) =
                  ENNReal.ofReal (mgf ξ P (t * inner ℝ u x / α)) := by
                have hm_z : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp ((t * inner ℝ u x / α) * z))) :=
                  (measurable_id.const_mul _).exp.ennreal_ofReal
                rw [lintegral_map hm_z hmeas_ξ]
                have hint_c := h7.integrable_exp_mul (t * inner ℝ u x / α)
                have h_c_ne_top : (∫⁻ ω, ENNReal.ofReal (Real.exp ((t * inner ℝ u x / α) * ξ ω)) ∂P) ≠ ⊤ := by
                  have h := hint_c.hasFiniteIntegral
                  simp only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] at h
                  exact h.ne
                rw [mgf, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
                  hint_c.aestronglyMeasurable, ENNReal.ofReal_toReal h_c_ne_top]
              rw [h_inner_eq]
              apply ENNReal.ofReal_le_ofReal
              calc mgf ξ P (t * inner ℝ u x / α)
                  ≤ Real.exp (((σ ^ 2 : NNReal) : ℝ) * (t * inner ℝ u x / α) ^ 2 / 2) :=
                    h7.mgf_le (t * inner ℝ u x / α)
                _ ≤ M₂ := by
                    apply Real.exp_le_exp.mpr
                    have h_inn_sq : (inner ℝ u x) ^ 2 ≤ (L : ℝ) ^ 2 := by
                      have h1 : |inner ℝ u x| ≤ (L : ℝ) := by
                        calc |inner ℝ u x| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
                          _ = ‖x‖ := by rw [hu, one_mul]
                          _ ≤ (L : ℝ) := hxL
                      nlinarith [abs_nonneg (inner ℝ u x), sq_abs (inner ℝ u x)]
                    have h_rew1 : ((σ ^ 2 : NNReal) : ℝ) * (t * inner ℝ u x / α) ^ 2 / 2 =
                        (inner ℝ u x) ^ 2 * (((σ : ℝ) ^ 2 / (α : ℝ) ^ 2) * t ^ 2 / 2) := by
                      push_cast; ring
                    have h_rew2 : ((L ^ 2 * σ ^ 2 / α ^ 2 : NNReal) : ℝ) * t ^ 2 / 2 =
                        (L : ℝ) ^ 2 * (((σ : ℝ) ^ 2 / (α : ℝ) ^ 2) * t ^ 2 / 2) := by
                      push_cast; ring
                    rw [h_rew1, h_rew2]
                    exact mul_le_mul_of_nonneg_right h_inn_sq (by positivity)
          _ = ENNReal.ofReal M₂ := by simp
      rw [← h_lint_eq] at h_lint_le
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h_lint_le
    calc (1 - ∫ ω, s (X ω) (ipwY β X ξ ω) * 1 ∂P) + ∫ ω, s (X ω) (ipwY β X ξ ω) * g₃ (X ω, ξ ω) ∂P
        ≤ (1 - (α : ℝ)) + (α : ℝ) * ∫ ω, Real.exp ((t * inner ℝ u (X ω) / α) * ξ ω) ∂P := h_step1
      _ ≤ (1 - (α : ℝ)) * M₂ + (α : ℝ) * M₂ := by
          gcongr
          exact le_mul_of_one_le_right (sub_nonneg.mpr hα1) hM₂_ge_one
      _ = M₂ := by ring
