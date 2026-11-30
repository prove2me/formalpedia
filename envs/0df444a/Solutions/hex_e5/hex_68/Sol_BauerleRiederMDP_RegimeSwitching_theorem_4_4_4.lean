-- Prove2me | solution 1 for BauerleRiederMDP.RegimeSwitching.theorem_4_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:00:39.437402+00:00
-- url     : https://prove2.me/submissions/f978e551-e40d-4300-93a1-5c2a0fc9f799

import Mathlib
import Definitions.hex_f3.hex_c2.Def_BauerleRiederMDP_RegimeSwitching_NoArbitrageLaw
import Definitions.hex_40.hex_1e.Def_BauerleRiederMDP_RegimeSwitching_IcvLE
import Definitions.hex_75.hex_b5.Def_BauerleRiederMDP_RegimeSwitching_powerValue
import Definitions.hex_3d.hex_36.Def_BauerleRiederMDP_RegimeSwitching_RegimeMarket
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


namespace BauerleRiederMDP.RegimeSwitching.P

/-- tangent extension of `φ` to the left of `y1` -/
noncomputable def A_text (φ φ' : ℝ → ℝ) (y1 : ℝ) (y : ℝ) : ℝ :=
  if y1 ≤ y then φ y else φ y1 + φ' y1 * (y - y1)

theorem A_text_hasDerivAt (φ φ' : ℝ → ℝ) (y1 : ℝ)
    (hd : ∀ y, y1 ≤ y → HasDerivAt φ (φ' y) y) (y : ℝ) :
    HasDerivAt (A_text φ φ' y1) (φ' (max y y1)) y := by
  have hL : ∀ z, HasDerivAt (fun y => φ y1 + φ' y1 * (y - y1)) (φ' y1) z := by
    intro z
    have := (((hasDerivAt_id z).sub_const y1).const_mul (φ' y1)).const_add (φ y1)
    simpa using this
  rcases lt_trichotomy y y1 with h | h | h
  · rw [max_eq_right h.le]
    refine (hL y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    simp [A_text, not_le.mpr (show z < y1 from hz)]
  · subst h
    rw [max_self]
    have h1 : HasDerivWithinAt (A_text φ φ' y) (φ' y) (Set.Ici y) y :=
      (hd y le_rfl).hasDerivWithinAt.congr (fun z hz => if_pos hz) (if_pos le_rfl)
    have h2 : HasDerivWithinAt (A_text φ φ' y) (φ' y) (Set.Iic y) y := by
      refine (hL y).hasDerivWithinAt.congr (fun z hz => ?_) ?_
      · by_cases hzy : y ≤ z
        · have : z = y := le_antisymm hz hzy
          subst this; simp [A_text]
        · simp [A_text, hzy]
      · simp [A_text]
    have := h2.union h1
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rw [max_eq_left h.le]
    refine (hd y h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [A_text, le_of_lt (show y1 < z from hz)]

theorem A_text_props (φ φ' : ℝ → ℝ) (y1 : ℝ)
    (hd : ∀ y, y1 ≤ y → HasDerivAt φ (φ' y) y) (hanti : AntitoneOn φ' (Set.Ici y1))
    (hpos : ∀ y, y1 ≤ y → 0 ≤ φ' y) :
    Continuous (A_text φ φ' y1) ∧ Monotone (A_text φ φ' y1) ∧
      ConcaveOn ℝ Set.univ (A_text φ φ' y1) ∧
      ∀ y, |A_text φ φ' y1 y - φ y1| ≤ φ' y1 * |y - y1| := by
  have hD := A_text_hasDerivAt φ φ' y1 hd
  have hdiff : Differentiable ℝ (A_text φ φ' y1) := fun y => (hD y).differentiableAt
  have hderiv : ∀ y, deriv (A_text φ φ' y1) y = φ' (max y y1) := fun y => (hD y).deriv
  refine ⟨hdiff.continuous, ?_, ?_, ?_⟩
  · exact monotone_of_deriv_nonneg hdiff (fun y => by rw [hderiv]; exact hpos _ (le_max_right _ _))
  · refine AntitoneOn.concaveOn_of_deriv convex_univ hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [interior_univ]
    intro x _ y _ hxy
    rw [hderiv, hderiv]
    exact hanti (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hxy le_rfl)
  · intro y
    have h0 := hpos y1 le_rfl
    by_cases hy : y1 ≤ y
    · simp only [A_text, if_pos hy]
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (s := Set.Ici y1)
        (C := φ' y1) (x := y1) (y := y)
        (fun x hx => (hd x hx).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpos x hx)]
          exact hanti (Set.mem_Ici.2 le_rfl) hx hx)
        (convex_Ici y1) (Set.mem_Ici.2 le_rfl) hy
      simpa [Real.norm_eq_abs] using this
    · simp only [A_text, if_neg hy]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h0]

/-- integrability of a function of linear growth of the coordinate -/
theorem A_int_lin (μ : Measure (Fin 1 → ℝ)) [IsFiniteMeasure μ]
    (hint : Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) μ) (g : ℝ → ℝ) (hg : Continuous g)
    (A B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ A + B * |y|) :
    Integrable (fun z : Fin 1 → ℝ => g (z 0)) μ ∧ Integrable g (μ.map (fun z => z 0)) := by
  have h1 : Integrable (fun z : Fin 1 → ℝ => g (z 0)) μ := by
    have hA : Integrable (fun z : Fin 1 → ℝ => A + B * ∑ k, |z k|) μ := by
      exact (integrable_const A).add (hint.const_mul B)
    refine hA.mono' (hg.comp (continuous_apply 0)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simpa [Real.norm_eq_abs, Fin.sum_univ_one] using hb (z 0)
  refine ⟨h1, ?_⟩
  exact (integrable_map_measure hg.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).2 h1

theorem A_transfer {μ ν : Measure (Fin 1 → ℝ)} (h : μ.support = ν.support) (c : ℝ)
    (hμ : ∀ᵐ z ∂μ, 0 ≤ 1 + c * z 0) : ∀ᵐ z ∂ν, 0 ≤ 1 + c * z 0 := by
  have hC : IsClosed {z : Fin 1 → ℝ | 0 ≤ 1 + c * z 0} :=
    isClosed_le continuous_const (by fun_prop)
  have h1 : μ.support ⊆ {z : Fin 1 → ℝ | 0 ≤ 1 + c * z 0} :=
    Measure.support_subset_of_isClosed hC hμ
  rw [h] at h1
  exact Filter.mem_of_superset Measure.support_mem_ae h1

theorem A_rpow_le (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (x : ℝ) : |x ^ γ| ≤ 1 + |x| := by
  refine (Real.abs_rpow_le_abs_rpow x γ).trans ?_
  rcases le_or_gt |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hγ0.le
    linarith [abs_nonneg x]
  · have := Real.rpow_le_rpow_of_exponent_le h.le hγ1.le
    rw [Real.rpow_one] at this
    linarith

theorem A_int_rpow (μ : Measure (Fin 1 → ℝ)) [IsFiniteMeasure μ]
    (hint : Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) μ) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (c : ℝ) :
    Integrable (fun z : Fin 1 → ℝ => (1 + c * z 0) ^ γ) μ := by
  refine (A_int_lin μ hint (fun y => (1 + c * y) ^ γ)
    ((Real.continuous_rpow_const hγ0.le).comp (by fun_prop)) 2 |c| (abs_nonneg c)
    (fun y => ?_)).1
  refine (A_rpow_le γ hγ0 hγ1 _).trans ?_
  have := abs_add_le 1 (c * y)
  rw [abs_one, abs_mul] at this
  linarith

theorem A_lint_eq (μ : Measure (Fin 1 → ℝ)) [IsFiniteMeasure μ]
    (hint : Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) μ) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (c : ℝ) (hadm : ∀ᵐ z ∂μ, 0 ≤ 1 + c * z 0) :
    ∫⁻ z, ENNReal.ofReal ((1 + c * z 0) ^ γ) ∂μ =
      ENNReal.ofReal (∫ z, (1 + c * z 0) ^ γ ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (A_int_rpow μ hint γ hγ0 hγ1 c)
    (hadm.mono fun z hz => Real.rpow_nonneg hz γ)).symm

theorem A_int_nonneg (μ : Measure (Fin 1 → ℝ)) (γ c : ℝ)
    (hadm : ∀ᵐ z ∂μ, 0 ≤ 1 + c * z 0) : 0 ≤ ∫ z, (1 + c * z 0) ^ γ ∂μ :=
  integral_nonneg_of_ae (hadm.mono fun z hz => Real.rpow_nonneg hz γ)

/-- `b^e (1+by)^r ≤ a^e (1+ay)^r` for `0 ≤ b ≤ a`, `0 < e`, `r ≤ 0 ≤ e + r`. -/
theorem A_key (b a y e r : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (he : 0 < e) (her : 0 ≤ e + r)
    (hr : r ≤ 0) (hby : 0 < 1 + b * y) (hay : 0 < 1 + a * y) :
    b ^ e * (1 + b * y) ^ r ≤ a ^ e * (1 + a * y) ^ r := by
  rcases hb.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow he.ne', zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hba _) (Real.rpow_nonneg hay.le _)
  · have ha : 0 < a := lt_of_lt_of_le h hba
    have hb' : 0 < 1 / b + y := by
      have : 1 / b + y = (1 + b * y) / b := by field_simp
      rw [this]; positivity
    have ha' : 0 < 1 / a + y := by
      have : 1 / a + y = (1 + a * y) / a := by field_simp
      rw [this]; positivity
    have e1 : b ^ e * (1 + b * y) ^ r = b ^ (e + r) * (1 / b + y) ^ r := by
      have : 1 + b * y = b * (1 / b + y) := by field_simp
      rw [this, Real.mul_rpow h.le hb'.le, Real.rpow_add h]; ring
    have e2 : a ^ e * (1 + a * y) ^ r = a ^ (e + r) * (1 / a + y) ^ r := by
      have : 1 + a * y = a * (1 / a + y) := by field_simp
      rw [this, Real.mul_rpow ha.le ha'.le, Real.rpow_add ha]; ring
    rw [e1, e2]
    have hab : 1 / a + y ≤ 1 / b + y := by
      have := one_div_le_one_div_of_le h hba
      linarith
    exact mul_le_mul (Real.rpow_le_rpow h.le hba her)
      (Real.rpow_le_rpow_of_nonpos ha' hab hr) (Real.rpow_nonneg hb'.le _)
      (Real.rpow_nonneg ha.le _)

/-- `v` increases along the icv order when the optimal fraction of the smaller law is `≥ 0`. -/
theorem powerValue_mono_of_icv (μ ν : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμint : Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) μ)
    (hνint : Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) ν)
    (hsupp : μ.support = ν.support)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (a : Fin 1 → ℝ) (ha : a ∈ admFrac μ)
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, a k * z k) ^ γ) ∂μ = powerValue μ γ)
    (hnn : 0 ≤ a 0)
    (hicv : IcvLE (μ.map (fun z => z 0)) (ν.map (fun z => z 0))) :
    powerValue μ γ ≤ powerValue ν γ := by
  have hadm : ∀ᵐ z ∂μ, 0 ≤ 1 + a 0 * z 0 := by
    simpa [admFrac, Fin.sum_univ_one] using ha
  have hadmν := A_transfer hsupp (a 0) hadm
  have key : ∀ ε > 0, ∫ z, (1 + a 0 * z 0) ^ γ ∂μ ≤ ∫ z, (1 + a 0 * z 0) ^ γ ∂ν + ε ^ γ := by
    intro ε hε
    set φ : ℝ → ℝ := fun t => (t + ε) ^ γ with hφ
    set φ' : ℝ → ℝ := fun t => γ * (t + ε) ^ (γ - 1) with hφ'
    have hd : ∀ t, 0 ≤ t → HasDerivAt φ (φ' t) t := by
      intro t ht
      have := ((hasDerivAt_id t).add_const ε).rpow_const (p := γ)
        (Or.inl (by simp; linarith))
      convert this using 1 <;> simp [hφ, hφ']
    have hanti : AntitoneOn φ' (Set.Ici 0) := by
      intro s hs t ht hst
      simp only [Set.mem_Ici] at hs ht
      simp only [φ']
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hγ0.le
    have hpos : ∀ t, 0 ≤ t → 0 ≤ φ' t := fun t ht =>
      mul_nonneg hγ0.le (Real.rpow_nonneg (by linarith) _)
    obtain ⟨hFc, hFm, hFcv, hFb⟩ := A_text_props φ φ' 0 hd hanti hpos
    set F := A_text φ φ' 0
    set f : ℝ → ℝ := fun y => F (1 + a 0 * y) with hf
    have hfc : Continuous f := hFc.comp (by fun_prop)
    have hfm : Monotone f := fun x y hxy =>
      hFm (by have := mul_le_mul_of_nonneg_left hxy hnn; linarith)
    have hfcv : ConcaveOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
      have := hFcv.2 (Set.mem_univ (1 + a 0 * x)) (Set.mem_univ (1 + a 0 * y)) hs ht hst
      have harg : 1 + a 0 * (s • x + t • y) = s • (1 + a 0 * x) + t • (1 + a 0 * y) := by
        simp only [smul_eq_mul]; linear_combination (-1 : ℝ) * hst
      simp only [f]; rw [harg]; exact this
    have hφ'0 : 0 ≤ φ' 0 := hpos 0 le_rfl
    have hfb : ∀ y, |f y| ≤ (|φ 0| + φ' 0) + φ' 0 * |a 0| * |y| := by
      intro y
      have h1 := hFb (1 + a 0 * y)
      have h2 := abs_sub_abs_le_abs_sub (F (1 + a 0 * y)) (φ 0)
      have h3 : |1 + a 0 * y - 0| ≤ 1 + |a 0| * |y| := by
        rw [sub_zero]
        have := abs_add_le 1 (a 0 * y)
        rwa [abs_one, abs_mul] at this
      have h4 := mul_le_mul_of_nonneg_left h3 hφ'0
      simp only [f]
      nlinarith
    have hBnn : 0 ≤ φ' 0 * |a 0| := mul_nonneg hφ'0 (abs_nonneg _)
    obtain ⟨hiμ, hiμm⟩ := A_int_lin μ hμint f hfc _ _ hBnn hfb
    obtain ⟨hiν, hiνm⟩ := A_int_lin ν hνint f hfc _ _ hBnn hfb
    have hfeq : ∀ y, 0 ≤ 1 + a 0 * y → f y = (1 + a 0 * y + ε) ^ γ := by
      intro y hy
      simp only [f, F, A_text, if_pos hy, φ]
    calc ∫ z, (1 + a 0 * z 0) ^ γ ∂μ ≤ ∫ z, f (z 0) ∂μ := by
          refine integral_mono_ae (A_int_rpow μ hμint γ hγ0 hγ1 _) hiμ ?_
          filter_upwards [hadm] with z hz
          rw [hfeq _ hz]
          exact Real.rpow_le_rpow hz (by linarith) hγ0.le
      _ = ∫ y, f y ∂(μ.map (fun z => z 0)) :=
          (integral_map (measurable_pi_apply 0).aemeasurable hfc.aestronglyMeasurable).symm
      _ ≤ ∫ y, f y ∂(ν.map (fun z => z 0)) := hicv f hfm hfcv hiμm hiνm
      _ = ∫ z, f (z 0) ∂ν :=
          integral_map (measurable_pi_apply 0).aemeasurable hfc.aestronglyMeasurable
      _ ≤ ∫ z, ((1 + a 0 * z 0) ^ γ + ε ^ γ) ∂ν := by
          refine integral_mono_ae hiν ((A_int_rpow ν hνint γ hγ0 hγ1 _).add
            (integrable_const _)) ?_
          filter_upwards [hadmν] with z hz
          rw [hfeq _ hz]
          exact Real.rpow_add_le_add_rpow hz hε.le hγ0.le hγ1.le
      _ = ∫ z, (1 + a 0 * z 0) ^ γ ∂ν + ε ^ γ := by
          rw [integral_add (A_int_rpow ν hνint γ hγ0 hγ1 _) (integrable_const _)]
          simp
  have key2 : ∫ z, (1 + a 0 * z 0) ^ γ ∂μ ≤ ∫ z, (1 + a 0 * z 0) ^ γ ∂ν := by
    by_contra hc
    push Not at hc
    set δ := (∫ z, (1 + a 0 * z 0) ^ γ ∂μ - ∫ z, (1 + a 0 * z 0) ^ γ ∂ν) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    have := key (δ ^ γ⁻¹) (Real.rpow_pos_of_pos hδ _)
    rw [Real.rpow_inv_rpow hδ.le hγ0.ne'] at this
    simp only [δ] at this
    linarith
  have haν : a ∈ admFrac ν := by simpa [admFrac, Fin.sum_univ_one] using hadmν
  rw [← hopt]
  simp only [Fin.sum_univ_one]
  rw [A_lint_eq μ hμint γ hγ0 hγ1 _ hadm]
  calc ENNReal.ofReal (∫ z, (1 + a 0 * z 0) ^ γ ∂μ)
      ≤ ENNReal.ofReal (∫ z, (1 + a 0 * z 0) ^ γ ∂ν) := ENNReal.ofReal_le_ofReal key2
    _ = ∫⁻ z, ENNReal.ofReal ((1 + a 0 * z 0) ^ γ) ∂ν :=
        (A_lint_eq ν hνint γ hγ0 hγ1 _ hadmν).symm
    _ ≤ powerValue ν γ := by
        unfold powerValue
        refine le_trans ?_ (le_iSup₂ (f := fun α (_ : α ∈ admFrac ν) =>
          ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂ν) a haν)
        simp [Fin.sum_univ_one]

theorem A_pos_of_ge (c a y : ℝ) (hc0 : 0 ≤ c) (hca : c < a) (hay : -1 ≤ a * y) :
    0 < 1 + c * y := by
  rcases le_or_gt 0 y with h | h
  · nlinarith [mul_nonneg hc0 h]
  · nlinarith [mul_lt_mul_of_neg_right hca h]

theorem A_hasDerivAt_pow (c p y : ℝ) (h : 0 < 1 + c * y) :
    HasDerivAt (fun y => (1 + c * y) ^ p) (c * p * (1 + c * y) ^ (p - 1)) y := by
  have := (((hasDerivAt_id y).const_mul c).const_add 1).rpow_const (p := p) (Or.inl h.ne')
  simpa using this

/-- Theorem 4.4.4 (corrected), in the form needed downstream. -/
theorem A_alpha_mono {EY : Type*} [Fintype EY] (M : RegimeMarket EY 1)
    (hint : ∀ j, Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin 1 → ℝ)))
    (hsupp : ∀ j k,
      (M.Q j : Measure (Fin 1 → ℝ)).support = (M.Q k : Measure (Fin 1 → ℝ)).support)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (αstar : EY → Fin 1 → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ)
    (huniq : ∀ j, ∀ α ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)),
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ → α = αstar j)
    (j k : EY)
    (hicv : IcvLE ((M.Q j : Measure (Fin 1 → ℝ)).map (fun z => z 0))
      ((M.Q k : Measure (Fin 1 → ℝ)).map (fun z => z 0)))
    (hk : 0 ≤ αstar k 0) :
    αstar j 0 ≤ αstar k 0 := by
  by_contra hlt
  rw [not_le] at hlt
  set Qj : Measure (Fin 1 → ℝ) := (M.Q j : Measure (Fin 1 → ℝ)) with hQj
  set Qk : Measure (Fin 1 → ℝ) := (M.Q k : Measure (Fin 1 → ℝ)) with hQk
  set a := αstar j 0 with ha_def
  set b := αstar k 0 with hb_def
  have ha0 : 0 < a := lt_of_le_of_lt hk hlt
  have haj : ∀ᵐ z ∂Qj, 0 ≤ 1 + a * z 0 := by
    have := (hopt j).1; simpa [admFrac, Fin.sum_univ_one] using this
  have hbk : ∀ᵐ z ∂Qk, 0 ≤ 1 + b * z 0 := by
    have := (hopt k).1; simpa [admFrac, Fin.sum_univ_one] using this
  have hak := A_transfer (hsupp j k) a haj
  have hbj := A_transfer (hsupp k j) b hbk
  set a' := (a + b) / 2 with ha'_def
  have ha'0 : 0 ≤ a' := by simp only [a']; linarith
  have ha'a : a' < a := by simp only [a']; linarith
  have hba' : b ≤ a' := by simp only [a']; linarith
  have havg : ∀ z : Fin 1 → ℝ, 1 + a' * z 0 = ((1 + a * z 0) + (1 + b * z 0)) / 2 := by
    intro z; simp only [a']; ring
  have ha'j : ∀ᵐ z ∂Qj, 0 ≤ 1 + a' * z 0 := by
    filter_upwards [haj, hbj] with z h1 h2; rw [havg]; linarith
  have ha'k : ∀ᵐ z ∂Qk, 0 ≤ 1 + a' * z 0 := by
    filter_upwards [hak, hbk] with z h1 h2; rw [havg]; linarith
  have hintj := hint j
  have hintk := hint k
  -- real values
  set g : Measure (Fin 1 → ℝ) → ℝ → ℝ := fun ρ α => ∫ z, (1 + α * z 0) ^ γ ∂ρ with hg
  -- optimality of b for k
  have hoptk : g Qk a' ≤ g Qk b := by
    have h1 : ∫⁻ z, ENNReal.ofReal ((1 + ∑ l, (fun _ : Fin 1 => a') l * z l) ^ γ) ∂Qk ≤
        powerValue Qk γ := by
      have hm : (fun _ : Fin 1 => a') ∈ admFrac Qk := by
        simpa [admFrac, Fin.sum_univ_one] using ha'k
      unfold powerValue
      exact le_iSup₂ (f := fun α (_ : α ∈ admFrac Qk) =>
          ∫⁻ z, ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Qk) _ hm
    rw [← (hopt k).2] at h1
    simp only [Fin.sum_univ_one] at h1
    rw [A_lint_eq Qk hintk γ hγ0 hγ1 _ ha'k, A_lint_eq Qk hintk γ hγ0 hγ1 _ hbk] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (A_int_nonneg Qk γ b hbk)).1 h1
  have hbadmj : αstar k ∈ admFrac Qj := by
    simpa [admFrac, Fin.sum_univ_one] using hbj
  have hoptj : g Qj b ≤ g Qj a := by
    have h1 : ∫⁻ z, ENNReal.ofReal ((1 + ∑ l, αstar k l * z l) ^ γ) ∂Qj ≤
        powerValue Qj γ := by
      unfold powerValue
      exact le_iSup₂ (f := fun α (_ : α ∈ admFrac Qj) =>
          ∫⁻ z, ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Qj) _ hbadmj
    rw [← (hopt j).2] at h1
    simp only [Fin.sum_univ_one] at h1
    rw [A_lint_eq Qj hintj γ hγ0 hγ1 _ hbj, A_lint_eq Qj hintj γ hγ0 hγ1 _ haj] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (A_int_nonneg Qj γ a haj)).1 h1
  -- the icv comparison
  set y1 : ℝ := -1 / a with hy1
  have hge : ∀ y, y1 ≤ y → -1 ≤ a * y := by
    intro y hy
    have := (div_le_iff₀ ha0).1 hy
    linarith
  have hpos1 : ∀ y, y1 ≤ y → 0 < 1 + a' * y := fun y hy => A_pos_of_ge a' a y ha'0 ha'a (hge y hy)
  have hpos2 : ∀ y, y1 ≤ y → 0 < 1 + b * y :=
    fun y hy => A_pos_of_ge b a y hk (lt_of_le_of_lt hba' ha'a) (hge y hy)
  set ψ : ℝ → ℝ := fun y => (1 + a' * y) ^ γ - (1 + b * y) ^ γ with hψ
  set ψ' : ℝ → ℝ := fun y => a' * γ * (1 + a' * y) ^ (γ - 1) - b * γ * (1 + b * y) ^ (γ - 1)
    with hψ'
  have hd : ∀ y, y1 ≤ y → HasDerivAt ψ (ψ' y) y := fun y hy =>
    (A_hasDerivAt_pow a' γ y (hpos1 y hy)).sub (A_hasDerivAt_pow b γ y (hpos2 y hy))
  have hpos : ∀ y, y1 ≤ y → 0 ≤ ψ' y := by
    intro y hy
    have := A_key b a' y 1 (γ - 1) hk hba' one_pos (by linarith) (by linarith)
      (hpos2 y hy) (hpos1 y hy)
    rw [Real.rpow_one, Real.rpow_one] at this
    simp only [ψ']
    nlinarith
  have hd2 : ∀ y, y1 ≤ y → HasDerivAt ψ'
      (a' * γ * (a' * (γ - 1) * (1 + a' * y) ^ (γ - 1 - 1)) -
        b * γ * (b * (γ - 1) * (1 + b * y) ^ (γ - 1 - 1))) y := fun y hy =>
    ((A_hasDerivAt_pow a' (γ - 1) y (hpos1 y hy)).const_mul (a' * γ)).sub
      ((A_hasDerivAt_pow b (γ - 1) y (hpos2 y hy)).const_mul (b * γ))
  have hanti : AntitoneOn ψ' (Set.Ici y1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici y1)
      (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ici]
      exact fun y hy => (hd2 y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hd2 y (le_of_lt hy)).deriv]
      have := A_key b a' y 2 (γ - 1 - 1) hk hba' two_pos (by linarith) (by linarith)
        (hpos2 y (le_of_lt hy)) (hpos1 y (le_of_lt hy))
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at this
      have hγγ : γ * (γ - 1) ≤ 0 := by nlinarith
      have : a' * γ * (a' * (γ - 1) * (1 + a' * y) ^ (γ - 1 - 1)) -
          b * γ * (b * (γ - 1) * (1 + b * y) ^ (γ - 1 - 1)) =
          (γ * (γ - 1)) * (a' ^ 2 * (1 + a' * y) ^ (γ - 1 - 1) -
            b ^ 2 * (1 + b * y) ^ (γ - 1 - 1)) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg hγγ (by linarith)
  obtain ⟨hEc, hEm, hEcv, hEb⟩ := A_text_props ψ ψ' y1 hd hanti hpos
  set e := A_text ψ ψ' y1
  have hψ'0 : 0 ≤ ψ' y1 := hpos y1 le_rfl
  have heb : ∀ y, |e y| ≤ (|ψ y1| + ψ' y1 * |y1|) + ψ' y1 * |y| := by
    intro y
    have h1 := hEb y
    have h2 := abs_sub_abs_le_abs_sub (e y) (ψ y1)
    have h3 : |y - y1| ≤ |y| + |y1| := abs_sub _ _
    have h4 := mul_le_mul_of_nonneg_left h3 hψ'0
    nlinarith
  obtain ⟨hiej, hiejm⟩ := A_int_lin Qj hintj e hEc _ _ hψ'0 heb
  obtain ⟨hiek, hiekm⟩ := A_int_lin Qk hintk e hEc _ _ hψ'0 heb
  have heeq : ∀ y, 0 ≤ 1 + a * y → e y = (1 + a' * y) ^ γ - (1 + b * y) ^ γ := by
    intro y hy
    have : y1 ≤ y := by
      simp only [y1]
      rw [div_le_iff₀ ha0]; linarith
    simp only [e, A_text, if_pos this, ψ]
  have hej : ∫ z, e (z 0) ∂Qj = g Qj a' - g Qj b := by
    rw [← integral_sub (A_int_rpow Qj hintj γ hγ0 hγ1 _) (A_int_rpow Qj hintj γ hγ0 hγ1 _)]
    refine integral_congr_ae ?_
    filter_upwards [haj] with z hz
    exact heeq _ hz
  have hek : ∫ z, e (z 0) ∂Qk = g Qk a' - g Qk b := by
    rw [← integral_sub (A_int_rpow Qk hintk γ hγ0 hγ1 _) (A_int_rpow Qk hintk γ hγ0 hγ1 _)]
    refine integral_congr_ae ?_
    filter_upwards [hak] with z hz
    exact heeq _ hz
  have hcmp : g Qj a' - g Qj b ≤ g Qk a' - g Qk b := by
    rw [← hej, ← hek,
      ← integral_map (measurable_pi_apply 0).aemeasurable hEc.aestronglyMeasurable,
      ← integral_map (measurable_pi_apply 0).aemeasurable hEc.aestronglyMeasurable]
    exact hicv e hEm hEcv hiejm hiekm
  -- concavity in the fraction
  have hconc : (g Qj a + g Qj b) / 2 ≤ g Qj a' := by
    have hia := A_int_rpow Qj hintj γ hγ0 hγ1 a
    have hib := A_int_rpow Qj hintj γ hγ0 hγ1 b
    have : (g Qj a + g Qj b) / 2 =
        ∫ z, ((1 + a * z 0) ^ γ + (1 + b * z 0) ^ γ) / 2 ∂Qj := by
      rw [integral_div, integral_add hia hib]
    rw [this]
    refine integral_mono_ae ((hia.add hib).div_const 2) (A_int_rpow Qj hintj γ hγ0 hγ1 _) ?_
    filter_upwards [haj, hbj] with z h1 h2
    have := (Real.concaveOn_rpow hγ0.le hγ1.le).2 (Set.mem_Ici.2 h1) (Set.mem_Ici.2 h2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [havg z]
    convert this using 2 <;> ring
  have heq : g Qj b = g Qj a := by linarith
  have hb_opt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ l, αstar k l * z l) ^ γ) ∂Qj = powerValue Qj γ := by
    rw [← (hopt j).2]
    simp only [Fin.sum_univ_one]
    rw [A_lint_eq Qj hintj γ hγ0 hγ1 _ hbj, A_lint_eq Qj hintj γ hγ0 hγ1 _ haj]
    exact congrArg ENNReal.ofReal heq
  have := huniq j (αstar k) hbadmj hb_opt
  have : b = a := by simp only [a, b]; rw [this]
  linarith

end BauerleRiederMDP.RegimeSwitching.P

open BauerleRiederMDP.RegimeSwitching

theorem solution {EY : Type*} [Fintype EY] (M : RegimeMarket EY 1)
    (hR : ∀ j, ∀ᵐ z ∂(M.Q j : Measure (Fin 1 → ℝ)), ∀ k, -1 < z k)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin 1 → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin 1 → ℝ)))
    (hsupp : ∀ j k,
      (M.Q j : Measure (Fin 1 → ℝ)).support = (M.Q k : Measure (Fin 1 → ℝ)).support)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (αstar : EY → Fin 1 → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ)
    (huniq : ∀ j, ∀ α ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)),
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ → α = αstar j)
    (j k : EY)
    (hicv : IcvLE ((M.Q j : Measure (Fin 1 → ℝ)).map (fun z => z 0))
      ((M.Q k : Measure (Fin 1 → ℝ)).map (fun z => z 0)))
    (hk : 0 ≤ αstar k 0) :
    αstar j 0 ≤ αstar k 0 :=
  BauerleRiederMDP.RegimeSwitching.P.A_alpha_mono M hint hsupp γ hγ0 hγ1 αstar hopt huniq j k hicv hk
