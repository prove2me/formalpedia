-- Prove2me | solution 1 for FewExperts.lemma_1_azuma_hoeffding
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:17:12.496938+00:00
-- url     : https://prove2.me/submissions/324cb6c8-1de8-4bf9-b5c4-742f6fbba9e4

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace FewExperts

open MeasureTheory ProbabilityTheory

/-- **Lemma 1 (Azuma–Hoeffding [CBL06, Lemma A.7]), both tails.**
Asi, Feldman, Kale, Koren, Singhal, Talwar, *A Few Experts Suffice* (manuscript, sha256
6f26c545…), Lemma 1, p.13 (PDF 14–15): "Let X₁, …, X_n be random variables such that
a_t ≤ X_t ≤ b_t almost surely and E[X_t | X₁, …, X_{t−1}] ≤ μ_t for every t. Then, for every
λ > 0, Pr[∑_{t=1}^n X_t ≥ ∑_{t=1}^n μ_t + λ] ≤ exp(−2λ²/∑_{t=1}^n (b_t − a_t)²). The analogous
lower-tail bound holds when the inequality on the conditional expectation is reversed."

The variables are `X 1, …, X n` on a probability space `(Ω, P)`; the constants are `a t`, `b t`,
`μ t`; the conditioning is on `ℱ (t − 1)` for a filtration `ℱ` to which `X` is adapted.

**Formalization Note** The paper conditions on `X₁, …, X_{t−1}`; here it is any filtration to
which `X` is adapted (the natural filtration is one). Probabilities are stated as upper bounds on
the (outer) measure of the event. `λ` is written `lam`. -/
theorem _root_.solution {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (n : ℕ) (a b μ : ℕ → ℝ)
    (hab : ∀ t ∈ Finset.Icc 1 n, ∀ᵐ ω ∂P, a t ≤ X t ω ∧ X t ω ≤ b t) :
    ((∀ t ∈ Finset.Icc 1 n, P[X t | ℱ (t - 1)] ≤ᵐ[P] fun _ => μ t) →
      ∀ lam : ℝ, 0 < lam →
        P {ω | ∑ t ∈ Finset.Icc 1 n, μ t + lam ≤ ∑ t ∈ Finset.Icc 1 n, X t ω} ≤
          ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / ∑ t ∈ Finset.Icc 1 n, (b t - a t) ^ 2))) ∧
    ((∀ t ∈ Finset.Icc 1 n, (fun _ => μ t) ≤ᵐ[P] P[X t | ℱ (t - 1)]) →
      ∀ lam : ℝ, 0 < lam →
        P {ω | ∑ t ∈ Finset.Icc 1 n, X t ω ≤ ∑ t ∈ Finset.Icc 1 n, μ t - lam} ≤
          ENNReal.ofReal (Real.exp (-2 * lam ^ 2 / ∑ t ∈ Finset.Icc 1 n, (b t - a t) ^ 2)))  := by
  classical
  have twopt : ∀ (p c t : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ c →
      (1 - p) * Real.exp (t * (-p * c)) + p * Real.exp (t * ((1 - p) * c)) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro p c t hp0 hp1 hc
    let ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (-p * c) + ENNReal.ofReal p • Measure.dirac ((1 - p) * c)
    haveI : IsProbabilityMeasure ν := by
      constructor
      simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      simp
    have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂ν = (1 - p) * g (-p * c) + p * g ((1 - p) * c) := by
      intro g
      simp only [ν]
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      · simp [ENNReal.toReal_ofReal, hp0, show 0 ≤ 1 - p by linarith, smul_eq_mul]
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
      · exact (integrable_dirac (by simp)).smul_measure (by simp)
    have hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (-p * c) ((1 - p) * c) := by
      simp only [ν]
      rw [ae_add_measure_iff]
      constructor
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
      · apply Measure.ae_smul_measure
        rw [ae_dirac_iff (by exact measurableSet_Icc)]
        constructor <;> nlinarith
    have hmean : ∫ x, (fun x : ℝ => x) x ∂ν = 0 := by
      rw [hint (fun x => x)]; ring
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := fun x : ℝ => x) (μ := ν)
      measurable_id.aemeasurable hsupp (by simpa using hmean)
    have := hsg.mgf_le t
    unfold ProbabilityTheory.mgf at this
    rw [hint (fun x => Real.exp (t * x))] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have e : (((‖(1 - p) * c - -p * c‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c / 2) ^ 2 := by
      have h1 : (1 - p) * c - -p * c = c := by ring
      rw [h1]
      push_cast
      rw [Real.norm_of_nonneg hc]
    rw [e]; ring
  have lin : ∀ (l x t c : ℝ), 0 ≤ c → l ≤ x → x ≤ l + c →
      Real.exp (t * x) ≤ (Real.exp (t * l) - (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * l)
        + (Real.exp (t * (l + c)) - Real.exp (t * l)) / c * x := by
    intro l x t c hc hl hu
    rcases hc.eq_or_lt with h0 | hpos
    · subst h0
      have : x = l := le_antisymm (by linarith) hl
      subst this
      simp
    · have hla0 : 0 ≤ (l + c - x) / c := div_nonneg (by linarith) hc
      have hla1 : 0 ≤ 1 - (l + c - x) / c := by
        rw [sub_nonneg, div_le_one hpos]; linarith
      have := convexOn_exp.2 (Set.mem_univ (t * l)) (Set.mem_univ (t * (l + c))) hla0 hla1 (by ring : (l + c - x) / c + (1 - (l + c - x) / c) = 1)
      simp only [smul_eq_mul] at this
      have e1 : (l + c - x) / c * (t * l) + (1 - (l + c - x) / c) * (t * (l + c)) = t * x := by
        field_simp; ring
      rw [e1] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
  have core : ∀ (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (V Zf : Ω → ℝ) (c : ℝ),
      Integrable V P → Measurable[m] Zf → 0 ≤ c → P[V | m] =ᵐ[P] 0 → (∀ᵐ ω ∂P, Zf ω ≤ V ω) →
      (∀ᵐ ω ∂P, V ω ≤ Zf ω + c) →
      (∀ᵐ ω ∂P, |V ω| ≤ c) ∧ ∀ t : ℝ, P[fun ω => Real.exp (t * V ω) | m] ≤ᵐ[P] fun _ => Real.exp (t ^ 2 * c ^ 2 / 8) := by
    intro m hm V Zf c hVi hZm hc hcond hlow hup
    letI : MeasurableSpace Ω := mΩ
    haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
    have hZm' : Measurable Zf := hZm.mono hm le_rfl
    have hZi : Integrable Zf P := by
      refine ((hVi.abs).add (integrable_const c)).mono' hZm'.aestronglyMeasurable ?_
      filter_upwards [hlow, hup] with ω h1 h2
      simp only [Real.norm_eq_abs, Pi.add_apply]
      rw [abs_le]
      constructor <;> linarith [abs_nonneg (V ω), neg_abs_le (V ω), le_abs_self (V ω)]
    have hW : Integrable (fun ω => Zf ω + c) P := hZi.add (integrable_const c)
    have hZc : P[Zf | m] = Zf := condExp_of_stronglyMeasurable hm hZm.stronglyMeasurable hZi
    have hWc : P[fun ω => Zf ω + c | m] = fun ω => Zf ω + c :=
      condExp_of_stronglyMeasurable hm (hZm.stronglyMeasurable.add stronglyMeasurable_const) hW
    have h1 : ∀ᵐ ω ∂P, Zf ω ≤ 0 := by
      have := condExp_mono (m := m) hZi hVi hlow
      filter_upwards [this, hcond] with ω h1 h2
      rw [hZc] at h1
      simpa [h2] using h1
    have h2 : ∀ᵐ ω ∂P, 0 ≤ Zf ω + c := by
      have := condExp_mono (m := m) hVi hW hup
      filter_upwards [this, hcond] with ω h1 h2
      rw [hWc] at h1
      simpa [h2] using h1
    have hVb0 : ∀ᵐ ω ∂P, |V ω| ≤ c := by
      filter_upwards [h1, h2, hlow, hup] with ω a b a1 b1
      rw [abs_le]; constructor <;> linarith
    refine ⟨hVb0, fun t => ?_⟩
    set β : Ω → ℝ := fun ω => (Real.exp (t * (Zf ω + c)) - Real.exp (t * Zf ω)) / c with hβ
    set α : Ω → ℝ := fun ω => Real.exp (t * Zf ω) - β ω * Zf ω with hα
    have hZb : ∀ᵐ ω ∂P, |Zf ω| ≤ c := by
      filter_upwards [h1, h2] with ω a b
      rw [abs_le]; constructor <;> linarith
    have hE : ∀ x : ℝ, |x| ≤ c → Real.exp (t * x) ≤ Real.exp (|t| * c) := by
      intro x hx
      apply Real.exp_le_exp.2
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul _ _
        _ ≤ |t| * c := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hβm : Measurable β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm'.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm'))).div_const c
    have hαm : Measurable α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm')).sub (hβm.mul hZm')
    have hβm' : Measurable[m] β := by
      simp only [hβ]
      exact ((Real.continuous_exp.measurable.comp (measurable_const.mul (hZm.add_const c))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul hZm))).div_const c
    have hαm' : Measurable[m] α := by
      simp only [hα]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZm)).sub (hβm'.mul hZm)
    set E : ℝ := Real.exp (|t| * c) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hβb : ∀ᵐ ω ∂P, ‖β ω‖ ≤ 2 * E * c⁻¹ := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      simp only [hβ, Real.norm_eq_abs]
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0; simp
      · rw [abs_div, abs_of_pos hcpos, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hc)
        have e1 := hE (Zf ω + c) (by rw [abs_of_nonneg hpos]; linarith)
        have e2 := hE (Zf ω) hb
        have p1 := Real.exp_pos (t * (Zf ω + c))
        have p2 := Real.exp_pos (t * Zf ω)
        rw [abs_le]; constructor <;> linarith
    have hαb : ∀ᵐ ω ∂P, ‖α ω‖ ≤ 3 * E := by
      filter_upwards [hZb, hβb] with ω hb hbb
      simp only [hα, Real.norm_eq_abs]
      have e2 := hE (Zf ω) hb
      have p2 := Real.exp_pos (t * Zf ω)
      have hbb' : |β ω| ≤ 2 * E * c⁻¹ := by simpa using hbb
      have h3 : |β ω * Zf ω| ≤ 2 * E := by
        rw [abs_mul]
        calc |β ω| * |Zf ω| ≤ (2 * E * c⁻¹) * c := mul_le_mul hbb' hb (abs_nonneg _) (by positivity)
          _ ≤ 2 * E := by
              rcases hc.eq_or_lt with h0 | hcpos
              · subst h0; simp; positivity
              · rw [mul_assoc, inv_mul_cancel₀ hcpos.ne', mul_one]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 h3]
    have hαint : Integrable α P := Integrable.of_bound hαm.aestronglyMeasurable (3 * E) hαb
    have hβVint : Integrable (fun ω => β ω * V ω) P := hVi.bdd_mul hβm.aestronglyMeasurable hβb
    have hVb : ∀ᵐ ω ∂P, |V ω| ≤ c := hVb0
    have hexpint : Integrable (fun ω => Real.exp (t * V ω)) P := by
      refine Integrable.of_bound ?_ E ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hVi.aestronglyMeasurable
      · filter_upwards [hVb] with ω hb
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hE _ hb
    have hsumint : Integrable (fun ω => α ω + β ω * V ω) P := hαint.add hβVint
    have hpt : ∀ᵐ ω ∂P, Real.exp (t * V ω) ≤ α ω + β ω * V ω := by
      filter_upwards [hlow, hup] with ω a b
      exact lin (Zf ω) (V ω) t c hc a b
    have step1 := condExp_mono (m := m) hexpint hsumint hpt
    have step2 : P[fun ω => α ω + β ω * V ω | m] =ᵐ[P] fun ω => α ω := by
      have e1 := condExp_add (m := m) hαint hβVint
      have e2 : P[α | m] = α := condExp_of_stronglyMeasurable hm hαm'.stronglyMeasurable hαint
      have e3 := condExp_mul_of_stronglyMeasurable_left (m := m) hβm'.stronglyMeasurable (g := V) hβVint hVi
      filter_upwards [e1, e3, hcond] with ω a b hc0
      simp only [Pi.add_apply] at a
      rw [e2] at a
      simp only [Pi.mul_apply] at b
      simp only [Pi.zero_apply] at hc0
      show P[fun ω => α ω + β ω * V ω | m] ω = α ω
      have b' : P[fun ω => β ω * V ω | m] ω = 0 := by
        rw [show (fun ω => β ω * V ω) = β * V from rfl, b, hc0]; simp
      rw [show (fun ω => α ω + β ω * V ω) = α + (fun ω => β ω * V ω) from rfl, a, b']
      simp
    have step3 : ∀ᵐ ω ∂P, α ω ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
      filter_upwards [hZb, h1, h2] with ω hb hneg hpos
      rcases hc.eq_or_lt with h0 | hcpos
      · subst h0
        have : Zf ω = 0 := by rw [abs_le] at hb; linarith [hb.1, hb.2]
        simp [hα, hβ, this]
      · have hp0 : 0 ≤ -Zf ω / c := div_nonneg (by linarith) hc
        have hp1 : -Zf ω / c ≤ 1 := by rw [div_le_one hcpos]; linarith
        have := twopt (-Zf ω / c) c t hp0 hp1 hc
        refine le_trans (le_of_eq ?_) this
        simp only [hα, hβ]
        have e1 : -(-Zf ω / c) * c = Zf ω := by field_simp
        have e2 : (1 - -Zf ω / c) * c = Zf ω + c := by field_simp; ring
        rw [e1, e2]
        field_simp
        ring
    exact (step1.trans step2.le).trans (step3.mono fun ω h => h)
  have tail : ∀ (G : ℕ → MeasurableSpace Ω) (V Z : ℕ → Ω → ℝ) (c : ℕ → ℝ) (n : ℕ),
      (∀ i, G i ≤ mΩ) →
      (∀ i < n, Integrable (V i) P) → (∀ i < n, Measurable[G i] (Z i)) → (∀ i < n, 0 ≤ c i) →
      (∀ i < n, P[V i | G i] =ᵐ[P] 0) → (∀ i < n, ∀ᵐ ω ∂P, Z i ω ≤ V i ω) →
      (∀ i < n, ∀ᵐ ω ∂P, V i ω ≤ Z i ω + c i) → (∀ i < n, ∀ j < i, Measurable[G i] (V j)) →
      ∀ ε : ℝ, 0 < ε → P.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
        ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ Finset.range n, c i ^ 2) := by
    intro G V Z c n hG hVi hZm hc hcond hlow hup hpast ε hε
    letI : MeasurableSpace Ω := mΩ
    have hVb : ∀ i < n, ∀ᵐ ω ∂P, |V i ω| ≤ c i := fun i hi =>
      (core (G i) (hG i) (V i) (Z i) (c i) (hVi i hi) (hZm i hi) (hc i hi) (hcond i hi) (hlow i hi) (hup i hi)).1
    have hSb : ∀ k ≤ n, ∀ᵐ ω ∂P, |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, c i := by
      intro k hk
      have : ∀ᵐ ω ∂P, ∀ i, i < k → |V i ω| ≤ c i := by
        rw [ae_all_iff]; intro i
        by_cases hik : i < k
        · filter_upwards [hVb i (lt_of_lt_of_le hik hk)] with ω h _
          exact h
        · exact Filter.Eventually.of_forall (fun ω h => absurd h hik)
      filter_upwards [this] with ω h
      calc |∑ i ∈ Finset.range k, V i ω| ≤ ∑ i ∈ Finset.range k, |V i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k, c i := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.1 hi))
    have hint : ∀ k ≤ n, ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) P := by
      intro k hk lam
      refine Integrable.of_bound (C := Real.exp (|lam| * ∑ i ∈ Finset.range k, c i)) ?_ ?_
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ (fun i hi => (hVi i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)).aestronglyMeasurable))
      · filter_upwards [hSb k hk] with ω h
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        calc lam * ∑ i ∈ Finset.range k, V i ω ≤ |lam * ∑ i ∈ Finset.range k, V i ω| := le_abs_self _
          _ = |lam| * |∑ i ∈ Finset.range k, V i ω| := abs_mul _ _
          _ ≤ |lam| * ∑ i ∈ Finset.range k, c i := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hmgf : ∀ k ≤ n, ∀ lam : ℝ, ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) ∂P
        ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) := by
      intro k
      induction k with
      | zero => intro _ lam; simp
      | succ k ih =>
        intro hk lam
        have hkn : k < n := hk
        have ihk := ih hkn.le lam
        have hSm : Measurable[G k] (fun ω => ∑ i ∈ Finset.range k, V i ω) := by
          have := Finset.measurable_sum (Finset.range k) (fun i hi => hpast k hkn i (Finset.mem_range.1 hi))
          convert this using 1
        have hgm : StronglyMeasurable[G k] (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul hSm)).stronglyMeasurable
        haveI : IsFiniteMeasure (P.trim (hG k)) := isFiniteMeasure_trim (hG k)
        have hh : Integrable (fun ω => Real.exp (lam * V k ω)) P := by
          refine Integrable.of_bound (C := Real.exp (|lam| * c k)) ?_ ?_
          · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
              (hVi k hkn).aestronglyMeasurable
          · filter_upwards [hVb k hkn] with ω h
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            apply Real.exp_le_exp.2
            calc lam * V k ω ≤ |lam * V k ω| := le_abs_self _
              _ = |lam| * |V k ω| := abs_mul _ _
              _ ≤ |lam| * c k := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        have hg : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω)) P := hint k hkn.le lam
        have hgh : Integrable (fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) * Real.exp (lam * V k ω)) P := by
          have := hint (k + 1) hk lam
          refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
          simp only [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hcexp := (core (G k) (hG k) (V k) (Z k) (c k) (hVi k hkn) (hZm k hkn) (hc k hkn) (hcond k hkn)
          (hlow k hkn) (hup k hkn)).2 lam
        set g : Ω → ℝ := fun ω => Real.exp (lam * ∑ i ∈ Finset.range k, V i ω) with hgdef
        set h : Ω → ℝ := fun ω => Real.exp (lam * V k ω) with hhdef
        have e1 : ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂P = ∫ ω, g ω * h ω ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          simp only [hgdef, hhdef, Finset.sum_range_succ, mul_add, Real.exp_add]
        have e2 := integral_condExp (μ := P) (m := G k) (hG k) (f := g * h)
        have e3 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := G k) hgm (g := h) hgh hh
        set K : ℝ := Real.exp (lam ^ 2 * c k ^ 2 / 8) with hK
        have hcint : Integrable (P[g * h | G k]) P := integrable_condExp
        have hrhs : Integrable (g * P[h | G k]) P := hcint.congr e3
        have hKint : Integrable (fun ω => g ω * K) P := hg.mul_const K
        have hle : (g * P[h | G k]) ≤ᵐ[P] fun ω => g ω * K := by
          filter_upwards [hcexp] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
        calc ∫ ω, Real.exp (lam * ∑ i ∈ Finset.range (k + 1), V i ω) ∂P
            = ∫ ω, g ω * h ω ∂P := e1
          _ = ∫ ω, (P[g * h | G k]) ω ∂P := by rw [e2]; rfl
          _ = ∫ ω, (g * P[h | G k]) ω ∂P := integral_congr_ae e3
          _ ≤ ∫ ω, g ω * K ∂P := integral_mono_ae hrhs hKint hle
          _ = (∫ ω, g ω ∂P) * K := integral_mul_const _ _
          _ ≤ Real.exp (lam ^ 2 * (∑ i ∈ Finset.range k, c i ^ 2) / 8) * K :=
              mul_le_mul_of_nonneg_right ihk (Real.exp_pos _).le
          _ = Real.exp (lam ^ 2 * (∑ i ∈ Finset.range (k + 1), c i ^ 2) / 8) := by
              rw [hK, ← Real.exp_add, Finset.sum_range_succ]
              congr 1
              ring
    have hCnn : 0 ≤ ∑ i ∈ Finset.range n, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rcases hCnn.eq_or_lt with h0 | hCpos
    · rw [← h0]
      simp only [div_zero, Real.exp_zero]
      exact measureReal_le_one
    · set C : ℝ := ∑ i ∈ Finset.range n, c i ^ 2 with hCdef
      set lam : ℝ := 4 * ε / C with hlam
      have hlam0 : 0 ≤ lam := by positivity
      have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i ∈ Finset.range n, V i ω)
        ε hlam0 (hint n le_rfl lam)
      calc P.real {ω | ε ≤ ∑ i ∈ Finset.range n, V i ω}
          ≤ Real.exp (-lam * ε) * ProbabilityTheory.mgf (fun ω => ∑ i ∈ Finset.range n, V i ω) P lam := hch
        _ ≤ Real.exp (-lam * ε) * Real.exp (lam ^ 2 * C / 8) :=
            mul_le_mul_of_nonneg_left (by simpa [ProbabilityTheory.mgf, hCdef] using hmgf n le_rfl lam) (Real.exp_pos _).le
        _ = Real.exp (-2 * ε ^ 2 / C) := by
            rw [← Real.exp_add]
            congr 1
            rw [hlam]
            field_simp
            ring
  have hshift : ∀ (f : ℕ → ℝ) (T : ℕ), ∑ t ∈ Finset.Icc 1 T, f t = ∑ i ∈ Finset.range T, f (i + 1) := by
    intro f T
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  have hmem : ∀ i < n, i + 1 ∈ Finset.Icc 1 n := fun i hi => by simp; omega
  have hXi : ∀ i < n, Integrable (X (i + 1)) P := by
    intro i hi
    refine Integrable.of_bound ((hX (i + 1)).mono (ℱ.le _)).aestronglyMeasurable (max |a (i + 1)| |b (i + 1)|) ?_
    filter_upwards [hab (i + 1) (hmem i hi)] with ω h
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le (a (i + 1)); have := le_max_left |a (i + 1)| |b (i + 1)|; linarith [h.1]
    · have := le_abs_self (b (i + 1)); have := le_max_right |a (i + 1)| |b (i + 1)|; linarith [h.2]
  have hac : ∀ i < n, a (i + 1) ≤ b (i + 1) := by
    intro i hi
    obtain ⟨ω, hω⟩ := (hab (i + 1) (hmem i hi)).exists
    exact hω.1.trans hω.2
  set Y : ℕ → Ω → ℝ := fun t => P[X t | ℱ (t - 1)] with hY
  have hYm : ∀ i, StronglyMeasurable[ℱ i] (Y (i + 1)) := by
    intro i
    have : StronglyMeasurable[ℱ (i + 1 - 1)] (P[X (i + 1) | ℱ (i + 1 - 1)]) := stronglyMeasurable_condExp
    simpa [hY] using this
  have hYi : ∀ i, Integrable (Y (i + 1)) P := fun i => integrable_condExp
  set V : ℕ → Ω → ℝ := fun i ω => X (i + 1) ω - Y (i + 1) ω with hV
  set Z : ℕ → Ω → ℝ := fun i ω => a (i + 1) - Y (i + 1) ω with hZ
  set c : ℕ → ℝ := fun i => b (i + 1) - a (i + 1) with hc
  have hVi : ∀ i < n, Integrable (V i) P := fun i hi => (hXi i hi).sub (hYi i)
  have hZm : ∀ i < n, Measurable[ℱ i] (Z i) := fun i _ => measurable_const.sub (hYm i).measurable
  have hcc : ∀ i < n, 0 ≤ c i := fun i hi => sub_nonneg.2 (hac i hi)
  have hcond : ∀ i < n, P[V i | ℱ i] =ᵐ[P] 0 := by
    intro i hi
    have e1 := condExp_sub (m := ℱ i) (hXi i hi) (hYi i)
    have e2 : P[Y (i + 1) | ℱ i] = Y (i + 1) :=
      condExp_of_stronglyMeasurable (ℱ.le i) (hYm i) (hYi i)
    have e3 : P[X (i + 1) | ℱ i] = Y (i + 1) := by simp [hY]
    filter_upwards [e1] with ω h
    simp only [Pi.sub_apply, Pi.zero_apply] at h ⊢
    have hVe : V i = X (i + 1) - Y (i + 1) := rfl
    rw [hVe, h, e2, e3]
    simp
  have hlow : ∀ i < n, ∀ᵐ ω ∂P, Z i ω ≤ V i ω := by
    intro i hi
    filter_upwards [hab (i + 1) (hmem i hi)] with ω h
    simp only [hZ, hV]; linarith [h.1]
  have hup : ∀ i < n, ∀ᵐ ω ∂P, V i ω ≤ Z i ω + c i := by
    intro i hi
    filter_upwards [hab (i + 1) (hmem i hi)] with ω h
    simp only [hZ, hV, hc]; linarith [h.2]
  have hpast : ∀ i < n, ∀ j < i, Measurable[ℱ i] (V j) := by
    intro i hi j hj
    have h1 : Measurable[ℱ i] (X (j + 1)) := (hX (j + 1)).measurable.mono (ℱ.mono (by omega)) le_rfl
    have h2 : Measurable[ℱ i] (Y (j + 1)) := (hYm j).measurable.mono (ℱ.mono (by omega)) le_rfl
    exact h1.sub h2
  have hcsum : ∑ t ∈ Finset.Icc 1 n, (b t - a t) ^ 2 = ∑ i ∈ Finset.range n, c i ^ 2 := hshift (fun t => (b t - a t) ^ 2) n
  have hconv : ∀ (S T : Set Ω) (B : ℝ), S ≤ᵐ[P] T → P.real T ≤ B → P S ≤ ENNReal.ofReal B := by
    intro S T B hST h
    calc P S ≤ P T := measure_mono_ae hST
      _ = ENNReal.ofReal (P.real T) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h
  constructor
  · intro hcon lam hlam
    have h := tail (fun i => ℱ i) V Z c n (fun i => ℱ.le i) hVi hZm hcc hcond hlow hup hpast lam hlam
    rw [hcsum]
    refine hconv _ _ _ ?_ h
    have hall : ∀ᵐ ω ∂P, ∀ i, i < n → Y (i + 1) ω ≤ μ (i + 1) := by
      rw [ae_all_iff]; intro i
      by_cases hi : i < n
      · filter_upwards [hcon (i + 1) (hmem i hi)] with ω h _
        simpa [hY] using h
      · exact Filter.Eventually.of_forall (fun ω h => absurd h hi)
    filter_upwards [hall] with ω hω hS
    have hS' : ∑ t ∈ Finset.Icc 1 n, μ t + lam ≤ ∑ t ∈ Finset.Icc 1 n, X t ω := hS
    show lam ≤ ∑ i ∈ Finset.range n, V i ω
    rw [hshift (fun t => μ t) n, hshift (fun t => X t ω) n] at hS'
    have : ∑ i ∈ Finset.range n, Y (i + 1) ω ≤ ∑ i ∈ Finset.range n, μ (i + 1) :=
      Finset.sum_le_sum (fun i hi => hω i (Finset.mem_range.1 hi))
    simp only [hV, Finset.sum_sub_distrib]
    linarith
  · intro hcon lam hlam
    have h := tail (fun i => ℱ i) (fun i ω => -V i ω) (fun i ω => -Z i ω - c i) c n (fun i => ℱ.le i)
      (fun i hi => (hVi i hi).neg) (fun i hi => (hZm i hi).neg.sub_const (c i)) hcc
      (fun i hi => by
        have := condExp_neg (μ := P) (V i) (ℱ i)
        filter_upwards [this, hcond i hi] with ω a b
        simp only [Pi.neg_apply, Pi.zero_apply] at a b ⊢
        rw [show (fun ω => -V i ω) = -V i from rfl, a, b]; simp)
      (fun i hi => by filter_upwards [hup i hi] with ω h; linarith)
      (fun i hi => by filter_upwards [hlow i hi] with ω h; linarith)
      (fun i hi j hj => (hpast i hi j hj).neg) lam hlam
    rw [hcsum]
    refine hconv _ _ _ ?_ h
    have hall : ∀ᵐ ω ∂P, ∀ i, i < n → μ (i + 1) ≤ Y (i + 1) ω := by
      rw [ae_all_iff]; intro i
      by_cases hi : i < n
      · filter_upwards [hcon (i + 1) (hmem i hi)] with ω h _
        simpa [hY] using h
      · exact Filter.Eventually.of_forall (fun ω h => absurd h hi)
    filter_upwards [hall] with ω hω hS
    have hS' : ∑ t ∈ Finset.Icc 1 n, X t ω ≤ ∑ t ∈ Finset.Icc 1 n, μ t - lam := hS
    show lam ≤ ∑ i ∈ Finset.range n, -V i ω
    rw [hshift (fun t => μ t) n, hshift (fun t => X t ω) n] at hS'
    have : ∑ i ∈ Finset.range n, μ (i + 1) ≤ ∑ i ∈ Finset.range n, Y (i + 1) ω :=
      Finset.sum_le_sum (fun i hi => hω i (Finset.mem_range.1 hi))
    simp only [hV, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linarith


end FewExperts

