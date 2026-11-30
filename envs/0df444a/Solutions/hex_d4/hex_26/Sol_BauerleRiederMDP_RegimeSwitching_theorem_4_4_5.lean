-- Prove2me | solution 1 for BauerleRiederMDP.RegimeSwitching.theorem_4_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:03:23.148197+00:00
-- url     : https://prove2.me/submissions/31b134f6-2bda-44f9-a16d-a6e0a8da576f

import Mathlib
import Definitions.hex_f3.hex_c2.Def_BauerleRiederMDP_RegimeSwitching_NoArbitrageLaw
import Definitions.hex_40.hex_1e.Def_BauerleRiederMDP_RegimeSwitching_IcvLE
import Definitions.hex_2d.hex_5b.Def_BauerleRiederMDP_RegimeSwitching_IsStochMonotone
import Definitions.hex_8c.hex_31.Def_BauerleRiederMDP_RegimeSwitching_J
import Definitions.hex_50.hex_d4.Def_BauerleRiederMDP_RegimeSwitching_dReg
import Theorems.hex_e5.hex_68.Thm_BauerleRiederMDP_RegimeSwitching_theorem_4_4_4
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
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
  set g : Measure (Fin 1 → ℝ) → ℝ → ℝ := fun ρ α => ∫ z, (1 + α * z 0) ^ γ ∂ρ with hg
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

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
set_option linter.unusedSectionVars false
variable {EY : Type*} [Fintype EY] [MeasurableSpace EY] [DiscreteMeasurableSpace EY] {d : ℕ}
lemma B_rpow_le_one_add {t γ : ℝ} (ht : 0 ≤ t) (hγ0 : 0 < γ) (hγ1 : γ < 1) : t ^ γ ≤ 1 + t := by
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_one ht h hγ0.le; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le
    rw [Real.rpow_one] at this; linarith
theorem powerValue_ne_top_of_opt (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) μ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (a : Fin d → ℝ) (ha : a ∈ admFrac μ)
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, a k * z k) ^ γ) ∂μ = powerValue μ γ) :
    powerValue μ γ ≠ ∞ := by
  rw [← hopt]
  apply ne_of_lt
  set A : ℝ := ∑ k, |a k|
  have hg : Integrable (fun z : Fin d → ℝ => 2 + A * ∑ k, |z k|) μ :=
    (integrable_const 2).add (hint.const_mul A)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg.lintegral_lt_top
  have ha' : ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, a k * z k := ha
  filter_upwards [ha'] with z hz
  apply ENNReal.ofReal_le_ofReal
  have h1 := B_rpow_le_one_add hz hγ0 hγ1
  have h2 : |∑ k, a k * z k| ≤ A * ∑ k, |z k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      (abs_nonneg _)
  have h3 := le_abs_self (∑ k, a k * z k)
  linarith
lemma B_dReg_succ (M : RegimeMarket EY d) (i β γ : ℝ) (n : ℕ) (j : EY) :
    dReg M i β γ (n + 1) j =
      (γ ^ (-(1 - γ)⁻¹) + (β * (1 + i) ^ γ *
          (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
        (∑ k, M.p j k * dReg M i β γ n k) ^ (1 - γ)⁻¹) ^ (1 - γ) := rfl
lemma B_gamma_rpow (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ * (γ ^ (-(1 - γ)⁻¹)) ^ (1 - γ) = 1 := by
  have h1 : (1 - γ) ≠ 0 := (sub_pos.2 hγ1).ne'
  rw [← Real.rpow_mul hγ0.le, neg_mul, inv_mul_cancel₀ h1, Real.rpow_neg_one,
    mul_inv_cancel₀ hγ0.ne']
theorem one_le_gamma_dReg (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (j : EY) :
    1 ≤ γ * dReg M i β γ n j := by
  induction n generalizing j with
  | zero =>
    show 1 ≤ γ * (1 / γ)
    rw [mul_one_div_cancel hγ0.ne']
  | succ n ih =>
    have hpos : ∀ k, 0 < dReg M i β γ n k := by
      intro k
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos hγ0.le h
      linarith [ih k]
    rw [B_dReg_succ]
    have hD : 0 ≤ ∑ k, M.p j k * dReg M i β γ n k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hpos k).le)
    have hv : 0 ≤ (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal := ENNReal.toReal_nonneg
    have h1i : 0 < 1 + i := by linarith
    have hB : 0 ≤ β * (1 + i) ^ γ * (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal :=
      mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
    have hX : 0 ≤ (β * (1 + i) ^ γ * (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal) ^
        (1 - γ)⁻¹ * (∑ k, M.p j k * dReg M i β γ n k) ^ (1 - γ)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hD _)
    calc (1 : ℝ) = γ * (γ ^ (-(1 - γ)⁻¹)) ^ (1 - γ) := (B_gamma_rpow γ hγ0 hγ1).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hγ0.le
        exact Real.rpow_le_rpow (Real.rpow_nonneg hγ0.le _) (by linarith) (by linarith)
lemma B_dReg_pos (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (j : EY) : 0 < dReg M i β γ n j := by
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hγ0.le h
  linarith [one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 n j]
lemma B_prod_eq (M : RegimeMarket EY d) (j : EY) (a : EY → ℝ) (ha : ∀ k, 0 ≤ a k)
    (h : (Fin d → ℝ) → ℝ) (hh : Measurable h) (hh0 : ∀ z, 0 ≤ h z) :
    ∫⁻ z, ENNReal.ofReal (a z.2 * h z.1)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) =
      ∫⁻ z, ENNReal.ofReal ((∑ k, M.p j k * a k) * h z) ∂(M.Q j : Measure (Fin d → ℝ)) := by
  rw [lintegral_prod _ ?meas]
  · congr 1; funext z
    have : ((M.transition j : ProbabilityMeasure EY) : Measure EY) =
        ∑ k, ENNReal.ofReal (M.p j k) • Measure.dirac k := rfl
    rw [this, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac]
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mul_nonneg (M.p_nonneg j k) (ha k)) (hh0 z))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (M.p_nonneg j k), mul_assoc]
  · exact (measurable_from_prod_countable_left (fun k => by dsimp only; fun_prop)).aemeasurable
lemma B_int_le (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q] (hNA : NoArbitrageLaw Q)
    (γ : ℝ) (hγ0 : 0 < γ) (hfin : powerValue Q γ ≠ ∞) (i : ℝ) (hi : 0 ≤ i)
    (A0 : ℝ) (hA0 : 0 ≤ A0) (e : ℝ) (he : 0 ≤ e) (φ : Fin d → ℝ)
    (hφ : ∀ᵐ z ∂Q, 0 ≤ (1 + i) * (e + ∑ l, φ l * z l)) :
    ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, φ l * z l)) : ℝ)) ^ γ) ∂Q ≤
      ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ * (powerValue Q γ).toReal) := by
  have h1i : 0 < 1 + i := by linarith
  rcases he.eq_or_lt with h0 | hpos
  · subst h0
    have hnn : ∀ᵐ z ∂Q, 0 ≤ ∑ l, φ l * z l := by
      filter_upwards [hφ] with z hz
      rw [zero_add] at hz
      exact (mul_nonneg_iff_of_pos_left h1i).1 hz
    have hz := hNA φ hnn
    have : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (0 + ∑ l, φ l * z l)) : ℝ)) ^ γ)
        ∂Q = ∫⁻ _z, 0 ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hz] with z hz
      rw [hz, add_zero, mul_zero, Real.toNNReal_zero, NNReal.coe_zero,
        Real.zero_rpow hγ0.ne', mul_zero, ENNReal.ofReal_zero]
    rw [this, lintegral_zero]
    exact bot_le
  · set α : Fin d → ℝ := fun l => φ l / e with hαdef
    have key : ∀ z : Fin d → ℝ, e + ∑ l, φ l * z l = e * (1 + ∑ l, α l * z l) := by
      intro z
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [hαdef]
      field_simp
    have hpe : 0 < (1 + i) * e := mul_pos h1i hpos
    have hα : ∀ᵐ z ∂Q, 0 ≤ 1 + ∑ l, α l * z l := by
      filter_upwards [hφ] with z hz
      rw [key, ← mul_assoc] at hz
      exact (mul_nonneg_iff_of_pos_left hpe).1 hz
    have hαadm : α ∈ admFrac Q := hα
    have hcongr : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, φ l * z l)) : ℝ))
        ^ γ) ∂Q = ∫⁻ z, ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ) *
          ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hα] with z hz
      rw [key, ← mul_assoc, Real.coe_toNNReal _ (mul_nonneg hpe.le hz),
        Real.mul_rpow hpe.le hz, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe.le _))]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe.le _)) (q := (powerValue Q γ).toReal),
      ENNReal.ofReal_toReal hfin]
    gcongr
    unfold powerValue
    exact le_iSup₂ (f := fun α (_ : α ∈ admFrac Q) =>
      ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂Q) α hαadm
lemma B_int_eq (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q]
    (γ : ℝ) (hfin : powerValue Q γ ≠ ∞) (i : ℝ) (hi : 0 ≤ i)
    (A0 : ℝ) (hA0 : 0 ≤ A0) (e : ℝ) (he : 0 ≤ e) (α : Fin d → ℝ) (hα : α ∈ admFrac Q)
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂Q = powerValue Q γ) :
    ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, e * α l * z l)) : ℝ)) ^ γ)
        ∂Q = ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ * (powerValue Q γ).toReal) := by
  have h1i : 0 < 1 + i := by linarith
  have hpe : 0 ≤ (1 + i) * e := mul_nonneg h1i.le he
  have key : ∀ z : Fin d → ℝ, e + ∑ l, e * α l * z l = e * (1 + ∑ l, α l * z l) := by
    intro z
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hα' : ∀ᵐ z ∂Q, 0 ≤ 1 + ∑ l, α l * z l := hα
  have hcongr : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, e * α l * z l)) :
      ℝ)) ^ γ) ∂Q = ∫⁻ z, ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ) *
        ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [hα'] with z hz
    rw [key, ← mul_assoc, Real.coe_toNNReal _ (mul_nonneg hpe hz),
      Real.mul_rpow hpe hz, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe _))]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hopt,
    ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe _)) (q := (powerValue Q γ).toReal),
    ENNReal.ofReal_toReal hfin]
lemma B_holder (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (K : ℝ) (hK : 0 ≤ K) (x c : ℝ)
    (hc0 : 0 ≤ c) (hcx : c ≤ x) :
    c ^ γ / γ + K * (x - c) ^ γ ≤ (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) * x ^ γ := by
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  have hxc : 0 ≤ x - c := by linarith
  have hconj : Real.HolderConjugate (1 - γ)⁻¹ (1 / γ) :=
    ⟨by rw [inv_inv, one_div, inv_inv, inv_one]; ring, inv_pos.2 h1, by positivity⟩
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := ![1 / γ, K])
    (g := ![c ^ γ, (x - c) ^ γ]) hconj
    (by intro i _; fin_cases i <;> simp [hK, hγ0.le])
    (by intro i _; fin_cases i <;> simp [Real.rpow_nonneg hc0, Real.rpow_nonneg hxc])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  have e1 : (c ^ γ) ^ (1 / γ) = c := by
    rw [← Real.rpow_mul hc0, mul_one_div_cancel hγ0.ne', Real.rpow_one]
  have e2 : ((x - c) ^ γ) ^ (1 / γ) = x - c := by
    rw [← Real.rpow_mul hxc, mul_one_div_cancel hγ0.ne', Real.rpow_one]
  have e3 : (1 / γ) ^ (1 - γ)⁻¹ = γ ^ (-(1 - γ)⁻¹) := by
    rw [Real.rpow_neg hγ0.le, one_div, Real.inv_rpow hγ0.le]
  have e4 : 1 / (1 - γ)⁻¹ = 1 - γ := by rw [one_div, inv_inv]
  rw [e1, e2, e3, add_sub_cancel, one_div_one_div, e4] at H
  have h5 : c ^ γ / γ = 1 / γ * c ^ γ := by ring
  have h6 : 1 / γ * c ^ γ = γ⁻¹ * c ^ γ := by ring
  linarith [H]
theorem bellman_step_le (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (x : ℝ≥0) (j : EY) (c : ℝ) (φ : Fin d → ℝ)
    (hc0 : 0 ≤ c) (hcx : c ≤ x)
    (hφ : ∀ᵐ z ∂(M.Q j : Measure (Fin d → ℝ)), 0 ≤ (1 + i) * ((x : ℝ) - c + ∑ l, φ l * z l)) :
    ENNReal.ofReal (C * (c ^ γ / γ)) +
      ∫⁻ z, ENNReal.ofReal (C * β * dReg M i β γ n z.2 *
          ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, φ l * z.1 l)) : ℝ)) ^ γ)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) ≤
      ENNReal.ofReal (C * dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by
  have hdpos := B_dReg_pos M i hi β hβ0 γ hγ0 hγ1
  have e := B_prod_eq M j (fun k => C * β * dReg M i β γ n k)
    (fun k => mul_nonneg (mul_nonneg hC hβ0.le) (hdpos n k).le)
    (fun z => ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, φ l * z l)) : ℝ)) ^ γ)
    (by fun_prop) (fun z => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  try simp only at e
  rw [e]
  set D := ∑ k, M.p j k * dReg M i β γ n k with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hdpos n k).le)
  have hsum : ∑ k, M.p j k * (C * β * dReg M i β γ n k) = C * β * D := by
    rw [hDdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  have hA0 : 0 ≤ C * β * D := mul_nonneg (mul_nonneg hC hβ0.le) hD
  have hint := B_int_le (M.Q j : Measure (Fin d → ℝ)) (hNA j) γ hγ0 (hfin j) i hi (C * β * D) hA0
    ((x : ℝ) - c) (by linarith) φ hφ
  refine (add_le_add_right hint _).trans ?_
  have h1i : 0 < 1 + i := by linarith
  set v := (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal with hvdef
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hcγ : 0 ≤ C * (c ^ γ / γ) := mul_nonneg hC (div_nonneg (Real.rpow_nonneg hc0 _) hγ0.le)
  have hxc : 0 ≤ (x : ℝ) - c := by linarith
  rw [← ENNReal.ofReal_add hcγ
    (mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg (mul_nonneg h1i.le hxc) _)) hv)]
  apply ENNReal.ofReal_le_ofReal
  set K := β * (1 + i) ^ γ * v * D with hKdef
  have hB : 0 ≤ β * (1 + i) ^ γ * v := mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
  have hK : 0 ≤ K := mul_nonneg hB hD
  have hH := B_holder γ hγ0 hγ1 K hK x c hc0 hcx
  have hdR : dReg M i β γ (n + 1) j = (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) := by
    rw [B_dReg_succ, hKdef, Real.mul_rpow hB hD]
  rw [hdR]
  calc C * (c ^ γ / γ) + C * β * D * ((1 + i) * ((x : ℝ) - c)) ^ γ * v
      = C * (c ^ γ / γ + K * ((x : ℝ) - c) ^ γ) := by
        rw [Real.mul_rpow h1i.le hxc, hKdef]; ring
    _ ≤ C * ((γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) * (x : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_left hH hC
    _ = _ := by ring
lemma B_opt_identity (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (K : ℝ) (hK : 0 ≤ K) (x : ℝ)
    (hx : 0 ≤ x) :
    let d := (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ)
    let c := x * (γ * d) ^ (-(1 - γ)⁻¹)
    0 ≤ c ∧ c ≤ x ∧ c ^ γ / γ + K * (x - c) ^ γ = d * x ^ γ := by
  intro d c
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  set δ := (1 - γ)⁻¹ with hδ
  set a := γ ^ (-δ) with hadef
  set b := K ^ δ with hbdef
  have ha : 0 < a := Real.rpow_pos_of_pos hγ0 _
  have hb : 0 ≤ b := Real.rpow_nonneg hK _
  have hS : 0 < a + b := by linarith
  have hδ1 : δ * (1 - γ) = 1 := by rw [hδ, inv_mul_cancel₀ h1.ne']
  have ha1 : a ^ (1 - γ) = 1 / γ := by
    rw [hadef, ← Real.rpow_mul hγ0.le, neg_mul, hδ1, Real.rpow_neg_one, one_div]
  have hb1 : b ^ (1 - γ) = K := by
    rw [hbdef, ← Real.rpow_mul hK, hδ1, Real.rpow_one]
  have hdd : d = (a + b) ^ (1 - γ) := rfl
  have hγd : γ * d = ((a + b) / a) ^ (1 - γ) := by
    rw [hdd, Real.div_rpow hS.le ha.le, ha1]
    field_simp
  have hcfrac : (γ * d) ^ (-δ) = a / (a + b) := by
    rw [hγd, ← Real.rpow_mul (div_nonneg hS.le ha.le), mul_neg, mul_comm, hδ1, Real.rpow_neg_one,
      inv_div]
  have hc : c = x * (a / (a + b)) := by simp only [c]; rw [hcfrac]
  have hxc : x - c = x * (b / (a + b)) := by
    rw [hc]; field_simp; ring
  have hab1 : a / (a + b) ≤ 1 := (div_le_one hS).2 (by linarith)
  refine ⟨by rw [hc]; exact mul_nonneg hx (div_nonneg ha.le hS.le), by
    rw [hc]; exact mul_le_of_le_one_right hx hab1, ?_⟩
  have hpa : a ^ γ * a ^ (1 - γ) = a := by
    rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
  have hpb : b ^ γ * b ^ (1 - γ) = b := by
    rw [← Real.rpow_add' hb (by norm_num), add_sub_cancel, Real.rpow_one]
  have hSγ : (a + b) ^ (1 - γ) = (a + b) / (a + b) ^ γ := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have hSγpos : 0 < (a + b) ^ γ := Real.rpow_pos_of_pos hS _
  show c ^ γ / γ + K * (x - c) ^ γ = (a + b) ^ (1 - γ) * x ^ γ
  rw [hxc, hc, Real.mul_rpow hx (div_nonneg ha.le hS.le), Real.mul_rpow hx (div_nonneg hb hS.le),
    Real.div_rpow ha.le hS.le, Real.div_rpow hb hS.le, hSγ, ← hb1]
  have hγinv : 1 / γ = a ^ (1 - γ) := ha1.symm
  rw [div_eq_mul_one_div _ γ, hγinv]
  field_simp
  rw [mul_comm (b ^ (1 - γ)) (b ^ γ), hpa, hpb]
theorem bellman_step_eq (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞)
    (αstar : EY → Fin d → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin d → ℝ)) =
          powerValue (M.Q j : Measure (Fin d → ℝ)) γ)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (x : ℝ≥0) (j : EY) :
    let c : ℝ := (x : ℝ) * (γ * dReg M i β γ (n + 1) j) ^ (-(1 - γ)⁻¹)
    ENNReal.ofReal (C * (c ^ γ / γ)) +
      ∫⁻ z, ENNReal.ofReal (C * β * dReg M i β γ n z.2 *
          ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, ((x : ℝ) - c) * αstar j l * z.1 l)) : ℝ)) ^ γ)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) =
      ENNReal.ofReal (C * dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by
  intro c
  have hdpos := B_dReg_pos M i hi β hβ0 γ hγ0 hγ1
  have e := B_prod_eq M j (fun k => C * β * dReg M i β γ n k)
    (fun k => mul_nonneg (mul_nonneg hC hβ0.le) (hdpos n k).le)
    (fun z => ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, ((x : ℝ) - c) * αstar j l * z l)) :
      ℝ)) ^ γ)
    (by fun_prop) (fun z => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  try simp only at e
  rw [e]
  set D := ∑ k, M.p j k * dReg M i β γ n k with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hdpos n k).le)
  have hsum : ∑ k, M.p j k * (C * β * dReg M i β γ n k) = C * β * D := by
    rw [hDdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  have hA0 : 0 ≤ C * β * D := mul_nonneg (mul_nonneg hC hβ0.le) hD
  have h1i : 0 < 1 + i := by linarith
  set v := (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal with hvdef
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  set K := β * (1 + i) ^ γ * v * D with hKdef
  have hB : 0 ≤ β * (1 + i) ^ γ * v := mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
  have hK : 0 ≤ K := mul_nonneg hB hD
  have hdR : dReg M i β γ (n + 1) j = (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) := by
    rw [B_dReg_succ, hKdef, Real.mul_rpow hB hD]
  obtain ⟨hc0, hcx, hid⟩ := B_opt_identity γ hγ0 hγ1 K hK x x.2
  try simp only at hc0 hcx hid
  rw [← hdR] at hc0 hcx hid
  have hxc : 0 ≤ (x : ℝ) - c := by simp only [c]; linarith
  have hint := B_int_eq (M.Q j : Measure (Fin d → ℝ)) γ (hfin j) i hi (C * β * D) hA0
    ((x : ℝ) - c) hxc (αstar j) (hopt j).1 (hopt j).2
  rw [hint]
  have hcγ : 0 ≤ C * (c ^ γ / γ) :=
    mul_nonneg hC (div_nonneg (Real.rpow_nonneg (by simp only [c]; exact hc0) _) hγ0.le)
  rw [← ENNReal.ofReal_add hcγ
    (mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg (mul_nonneg h1i.le hxc) _)) hv)]
  congr 1
  calc C * (c ^ γ / γ) + C * β * D * ((1 + i) * ((x : ℝ) - c)) ^ γ * v
      = C * (c ^ γ / γ + K * ((x : ℝ) - c) ^ γ) := by
        rw [Real.mul_rpow h1i.le hxc, hKdef]; ring
    _ = C * (dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by rw [hid]
    _ = _ := by ring
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
open Finset Preorder
variable {E A Z : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace Z]
theorem C_markov_step (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E) (k : ℕ)
    (H : (Π _ : Iic k, E) × E → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H (frestrictLe k ω, ω (k + 1)) ∂pathMeasure M π n x =
      ∫⁻ ω, ∫⁻ y, H (frestrictLe k ω, y) ∂stepKernel M π (n + k) (ω k)
        ∂pathMeasure M π n x := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => E) (μ₀ := Measure.dirac x)
    (κ := fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)) (a := k)
  have hpm : pathMeasure M π n x = Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _)) := rfl
  rw [hpm]
  set μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _))
  have hm1 : Measurable (fun ω : ℕ → E => (frestrictLe (π := fun _ => E) k ω, ω (k + 1))) :=
    (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
  calc ∫⁻ ω, H (frestrictLe k ω, ω (k + 1)) ∂μ
      = ∫⁻ p, H p ∂(μ.map (fun ω => (frestrictLe k ω, ω (k + 1)))) :=
        (lintegral_map hH hm1).symm
    _ = ∫⁻ p, H p ∂((μ.map (frestrictLe k)) ⊗ₘ
          ((stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
            (measurable_pi_apply _))) := by rw [key]
    _ = ∫⁻ h, ∫⁻ y, H (h, y) ∂((stepKernel M π (n + k)).comap
          (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) h)
          ∂(μ.map (frestrictLe k)) := Measure.lintegral_compProd hH
    _ = ∫⁻ ω, ∫⁻ y, H (frestrictLe k ω, y) ∂stepKernel M π (n + k) (ω k) ∂μ := by
        rw [lintegral_map (hH.lintegral_kernel_prod_right') (measurable_frestrictLe k)]
        rfl
theorem C_initial (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E)
    (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (ω 0) ∂pathMeasure M π n x = F x := by
  have hpm : pathMeasure M π n x = Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _)) := rfl
  rw [hpm]
  set μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _))
  have hG : Measurable (fun h : Π _ : Iic 0, E => F (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)) := by
    fun_prop
  calc ∫⁻ ω, F (ω 0) ∂μ
      = ∫⁻ h, F (h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∂(μ.map (frestrictLe 0)) :=
        (lintegral_map (μ := μ) hG (measurable_frestrictLe (X := fun _ => E) 0)).symm
    _ = F x := by
        simp only [μ, Kernel.trajMeasure]
        rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp, lintegral_map hG (by fun_prop)]
        exact lintegral_dirac' x hF
theorem C_Iic_eq_range (k : ℕ) : Iic k = range (k + 1) := by
  ext l; simp
theorem C_step_sum (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (k : ℕ)
    (W : E → ℝ≥0∞) (hW : Measurable W) (ρ : ℕ → E → ℝ≥0∞) (hρ : ∀ l, Measurable (ρ l)) :
    ∫⁻ ω, ((∑ l ∈ range (k + 1), ρ l (ω l)) + W (ω (k + 1))) ∂pathMeasure M π 0 x =
      ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + (ρ k (ω k) + ∫⁻ y, W y ∂stepKernel M π k (ω k)))
        ∂pathMeasure M π 0 x := by
  have hH : Measurable (fun p : (Π _ : Iic k, E) × E => (∑ l : Iic k, ρ l (p.1 l)) + W p.2) := by
    refine Measurable.add ?_ (hW.comp measurable_snd)
    refine Finset.measurable_sum _ (fun l _ => ?_)
    exact (hρ l).comp ((measurable_pi_apply l).comp measurable_fst)
  have hsum : ∀ ω : ℕ → E, (∑ l : Iic k, ρ l (frestrictLe (π := fun _ => E) k ω l)) =
      ∑ l ∈ range (k + 1), ρ l (ω l) := by
    intro ω
    rw [← C_Iic_eq_range]
    exact Finset.sum_coe_sort (Iic k) (fun l => ρ l (ω l))
  have h1 := C_markov_step M π 0 x k _ hH
  simp only [hsum, zero_add] at h1
  rw [h1]
  refine lintegral_congr (fun ω => ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    Finset.sum_range_succ, add_assoc]
theorem C_verify_le (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π k s ≤ W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π 0 x ≤ W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π 0 x ≤ W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π 0 x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [C_step_sum M π x k _ (hW (k + 1)) ρ hρ]
      refine le_trans (lintegral_mono (fun ω => ?_)) (ih (by omega))
      exact add_le_add_right (hB k (by omega) (ω k)) _
  exact this N le_rfl
theorem C_verify_eq (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π k s = W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π 0 x = W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π 0 x = W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π 0 x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [C_step_sum M π x k _ (hW (k + 1)) ρ hρ]
      refine Eq.trans (lintegral_congr (fun ω => ?_)) (ih (by omega))
      rw [hB k (by omega) (ω k)]
  exact this N le_rfl
theorem C_policyValue_eq (M : DisturbanceMDM E A Z) (g : E → ℝ) (N : ℕ) (π : MarkovPolicy E A)
    (x : E) (hr : ∀ l < N, ∀ s, 0 ≤ M.r l (s, π.f l s)) (hg : ∀ s, 0 ≤ g s) :
    policyValue M g N π 0 x =
      ((∫⁻ ω, ((∑ l ∈ range N, ENNReal.ofReal (M.r l (ω l, π.f l (ω l)))) +
        ENNReal.ofReal (g (ω N))) ∂pathMeasure M π 0 x : ℝ≥0∞) : EReal) := by
  have hnn : ∀ ω : ℕ → E, 0 ≤ ∑ l ∈ range N, M.r l (ω l, π.f l (ω l)) + g (ω N) := fun ω =>
    add_nonneg (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _)
  unfold policyValue eint
  simp only [Nat.sub_zero, zero_add, EReal.real_coe_toENNReal]
  have h0 : ∀ ω : ℕ → E, (-(((∑ l ∈ range N, M.r l (ω l, π.f l (ω l)) + g (ω N) : ℝ)) : EReal)).toENNReal = 0 := by
    intro ω
    apply EReal.toENNReal_of_nonpos
    rw [← EReal.coe_neg]
    exact_mod_cast neg_nonpos.2 (hnn ω)
  simp only [h0, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  congr 2
  funext ω
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _),
    ENNReal.ofReal_sum_of_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)]
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
open Finset
theorem D_stepKernel_lintegral {E A Z : Type*} [MeasurableSpace E] [MeasurableSpace A]
    [MeasurableSpace Z] (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (k : ℕ) (s : E)
    (W : E → ℝ≥0∞) (hW : Measurable W) :
    ∫⁻ y, W y ∂stepKernel M π k s = ∫⁻ z, W (M.T k (s, π.f k s) z) ∂M.QZ k (s, π.f k s) := by
  have hT : Measurable (fun p : E × Z => M.T k (p.1, π.f k p.1) p.2) :=
    (M.measurable_T k).comp ((measurable_fst.prodMk ((π.measurable_f k).comp measurable_fst)).prodMk
      measurable_snd)
  have := M.isMarkovKernel_QZ k
  unfold stepKernel
  rw [Kernel.map_apply _ hT, lintegral_map hW hT, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Measure.dirac_prod]
  exact lintegral_map (f := fun a : E × Z => W (M.T k (a.1, π.f k a.1) a.2)) (hW.comp hT)
    measurable_prodMk_left
variable {EY : Type*} [Fintype EY] [MeasurableSpace EY] [DiscreteMeasurableSpace EY] {d : ℕ}
theorem D_upper (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin d → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (αstar : EY → Fin d → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin d → ℝ)) =
          powerValue (M.Q j : Measure (Fin d → ℝ)) γ)
    (n : ℕ) (π : MarkovPolicy (ℝ≥0 × EY) (ℝ × (Fin d → ℝ)))
    (hπ : π.IsAdmissible (regimeModel M i β (fun c => c ^ γ / γ)) 0 n) (x : ℝ≥0) (j : EY) :
    policyValue (regimeModel M i β (fun c => c ^ γ / γ)) (fun s => β ^ n * ((s.1 : ℝ) ^ γ / γ)) n π 0 (x, j)
      ≤ ((dReg M i β γ n j * (x : ℝ) ^ γ : ℝ) : EReal) := by
  have hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞ := fun j =>
    powerValue_ne_top_of_opt _ (hint j) γ hγ0 hγ1 (αstar j) (hopt j).1 (hopt j).2
  have hdpos : ∀ m j, 0 < dReg M i β γ m j := fun m j => by
    have := one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 m j
    by_contra h
    push Not at h
    nlinarith
  set Mo := regimeModel M i β (fun c => c ^ γ / γ) with hMo
  set W : ℕ → ℝ≥0 × EY → ℝ≥0∞ := fun k s =>
    ENNReal.ofReal (β ^ k * dReg M i β γ (n - k) s.2 * (s.1 : ℝ) ^ γ) with hWdef
  have hW : ∀ k, Measurable (W k) := fun k =>
    measurable_from_prod_countable_left (fun j => by fun_prop)
  have hg : ∀ s : ℝ≥0 × EY, 0 ≤ β ^ n * ((s.1 : ℝ) ^ γ / γ) := fun s => by positivity
  have hWN : ∀ s, W n s = ENNReal.ofReal (β ^ n * ((s.1 : ℝ) ^ γ / γ)) := by
    intro s
    simp only [hWdef, Nat.sub_self, dReg]
    congr 1
    ring
  have hW0 : W 0 (x, j) = ENNReal.ofReal (dReg M i β γ n j * (x : ℝ) ^ γ) := by
    simp only [hWdef, pow_zero, one_mul, Nat.sub_zero]
  have hcoe : ((ENNReal.ofReal (dReg M i β γ n j * (x : ℝ) ^ γ) : ℝ≥0∞) : EReal) =
      ((dReg M i β γ n j * (x : ℝ) ^ γ : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hdpos n j; positivity)]
  have hr : ∀ l < n, ∀ s, 0 ≤ Mo.r l (s, π.f l s) := by
    intro l hl s
    have h := (hπ l (Nat.zero_le _) hl s).1
    show 0 ≤ β ^ l * ((π.f l s).1 ^ γ / γ)
    positivity
  rw [C_policyValue_eq Mo _ n π (x, j) hr hg]
  have hρ : ∀ l, Measurable (fun s => ENNReal.ofReal (Mo.r l (s, π.f l s))) := by
    intro l
    show Measurable (fun s => ENNReal.ofReal (β ^ l * ((π.f l s).1 ^ γ / γ)))
    have := π.measurable_f l
    fun_prop
  have key := C_verify_le Mo π (x, j) n W hW _ hρ ?_
  · rw [← hcoe, ← hW0]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_trans (le_of_eq ?_) key)
    refine lintegral_congr (fun ω => ?_)
    rw [hWN]
  · intro k hk s
    obtain ⟨x', j'⟩ := s
    rw [D_stepKernel_lintegral Mo π k _ _ (hW (k + 1))]
    have hadm := hπ k (Nat.zero_le _) hk (x', j')
    obtain ⟨h1, h2, h3⟩ := hadm
    have e1 : n - k = (n - (k + 1)) + 1 := by omega
    have := bellman_step_le M i hi β hβ0 hNA γ hγ0 hγ1 hfin (n - (k + 1)) (β ^ k)
      (by positivity) x' j' (π.f k (x', j')).1 (π.f k (x', j')).2 h1 h2 h3
    rw [← e1] at this
    convert this using 2
    · rfl
    refine lintegral_congr (fun z => ?_)
    simp only [hWdef, pow_succ]
    rfl
theorem D_opt_policy (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin d → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (αstar : EY → Fin d → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin d → ℝ)) =
          powerValue (M.Q j : Measure (Fin d → ℝ)) γ)
    (n : ℕ) :
    ∃ π : MarkovPolicy (ℝ≥0 × EY) (ℝ × (Fin d → ℝ)),
      (∀ k < n, ∀ (x : ℝ≥0) j, π.f k (x, j) =
          ((x : ℝ) * (γ * dReg M i β γ (n - k) j) ^ (-(1 - γ)⁻¹),
            fun l => ((x : ℝ) - (x : ℝ) * (γ * dReg M i β γ (n - k) j) ^ (-(1 - γ)⁻¹)) *
              αstar j l)) ∧
      π.IsAdmissible (regimeModel M i β (fun c => c ^ γ / γ)) 0 n ∧
      ∀ (x : ℝ≥0) j, policyValue (regimeModel M i β (fun c => c ^ γ / γ))
          (fun s => β ^ n * ((s.1 : ℝ) ^ γ / γ)) n π 0 (x, j) =
        ((dReg M i β γ n j * (x : ℝ) ^ γ : ℝ) : EReal) := by
  have hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞ := fun j =>
    powerValue_ne_top_of_opt _ (hint j) γ hγ0 hγ1 (αstar j) (hopt j).1 (hopt j).2
  have hdpos : ∀ m j, 0 < dReg M i β γ m j := fun m j => by
    have := one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 m j
    by_contra h
    push Not at h
    nlinarith
  set Mo := regimeModel M i β (fun c => c ^ γ / γ) with hMo
  set W : ℕ → ℝ≥0 × EY → ℝ≥0∞ := fun k s =>
    ENNReal.ofReal (β ^ k * dReg M i β γ (n - k) s.2 * (s.1 : ℝ) ^ γ) with hWdef
  have hW : ∀ k, Measurable (W k) := fun k =>
    measurable_from_prod_countable_left (fun j => by fun_prop)
  have hg : ∀ s : ℝ≥0 × EY, 0 ≤ β ^ n * ((s.1 : ℝ) ^ γ / γ) := fun s => by positivity
  have hWN : ∀ s, W n s = ENNReal.ofReal (β ^ n * ((s.1 : ℝ) ^ γ / γ)) := by
    intro s
    simp only [hWdef, Nat.sub_self, dReg]
    congr 1
    ring
  let fstar : ℕ → ℝ≥0 × EY → ℝ × (Fin d → ℝ) := fun k s =>
    ((s.1 : ℝ) * (γ * dReg M i β γ (n - k) s.2) ^ (-(1 - γ)⁻¹),
      fun l => ((s.1 : ℝ) - (s.1 : ℝ) * (γ * dReg M i β γ (n - k) s.2) ^ (-(1 - γ)⁻¹)) *
        αstar s.2 l)
  have hfm : ∀ k, Measurable (fstar k) := fun k =>
    measurable_from_prod_countable_left (fun j => by fun_prop)
  let πs : MarkovPolicy (ℝ≥0 × EY) (ℝ × (Fin d → ℝ)) := ⟨fstar, hfm⟩
  have hcle : ∀ k (s : ℝ≥0 × EY), (γ * dReg M i β γ (n - k) s.2) ^ (-(1 - γ)⁻¹) ≤ 1 := by
    intro k s
    apply Real.rpow_le_one_of_one_le_of_nonpos (one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 _ _)
    have : 0 < 1 - γ := by linarith
    have := inv_pos.2 this
    linarith
  have hadm : πs.IsAdmissible Mo 0 n := by
    intro k _ _ s
    obtain ⟨x', j'⟩ := s
    have hc1 := hcle k (x', j')
    have hc0 : 0 ≤ (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹) := by
      apply Real.rpow_nonneg; have := hdpos (n - k) j'; positivity
    have hx : (0 : ℝ) ≤ x' := x'.2
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (x' : ℝ) * _
      positivity
    · show (x' : ℝ) * _ ≤ x'
      nlinarith
    · filter_upwards [(hopt j').1] with z hz
      show 0 ≤ (1 + i) * ((x' : ℝ) - (x' : ℝ) * _ + ∑ l, ((x' : ℝ) - (x' : ℝ) * _) * αstar j' l * z l)
      have e : ∑ l, ((x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹)) *
          αstar j' l * z l = ((x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹))
            * ∑ l, αstar j' l * z l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [e]
      have hxc : 0 ≤ (x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹) := by
        nlinarith
      have : (x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹) +
          ((x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^ (-(1 - γ)⁻¹)) *
            ∑ l, αstar j' l * z l = ((x' : ℝ) - (x' : ℝ) * (γ * dReg M i β γ (n - k) j') ^
              (-(1 - γ)⁻¹)) * (1 + ∑ l, αstar j' l * z l) := by ring
      rw [this]
      have : (0 : ℝ) ≤ 1 + i := by linarith
      positivity
  refine ⟨πs, fun k _ x j => rfl, hadm, fun x j => ?_⟩
  have hW0 : W 0 (x, j) = ENNReal.ofReal (dReg M i β γ n j * (x : ℝ) ^ γ) := by
    simp only [hWdef, pow_zero, one_mul, Nat.sub_zero]
  have hcoe : ((ENNReal.ofReal (dReg M i β γ n j * (x : ℝ) ^ γ) : ℝ≥0∞) : EReal) =
      ((dReg M i β γ n j * (x : ℝ) ^ γ : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hdpos n j; positivity)]
  symm
  have hr : ∀ l < n, ∀ s, 0 ≤ Mo.r l (s, πs.f l s) := by
    intro l hl s
    have h := (hadm l (Nat.zero_le _) hl s).1
    show 0 ≤ β ^ l * ((πs.f l s).1 ^ γ / γ)
    positivity
  rw [C_policyValue_eq Mo _ n πs (x, j) hr hg]
  have hρ : ∀ l, Measurable (fun s => ENNReal.ofReal (Mo.r l (s, πs.f l s))) := by
    intro l
    show Measurable (fun s => ENNReal.ofReal (β ^ l * ((πs.f l s).1 ^ γ / γ)))
    have := πs.measurable_f l
    fun_prop
  have key := C_verify_eq Mo πs (x, j) n W hW _ hρ ?_
  · rw [← hcoe, ← hW0, ← key]
    congr 1
    refine lintegral_congr (fun ω => ?_)
    rw [hWN]
  · intro k hk s
    obtain ⟨x', j'⟩ := s
    rw [D_stepKernel_lintegral Mo πs k _ _ (hW (k + 1))]
    have e1 : n - k = (n - (k + 1)) + 1 := by omega
    have := bellman_step_eq M i hi β hβ0 γ hγ0 hγ1 hfin αstar hopt (n - (k + 1)) (β ^ k)
      (by positivity) x' j'
    simp only at this
    rw [← e1] at this
    convert this using 2
    · rfl
    refine lintegral_congr (fun z => ?_)
    simp only [hWdef, pow_succ]
    rfl
theorem D_J_eq (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin d → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (αstar : EY → Fin d → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin d → ℝ)) =
          powerValue (M.Q j : Measure (Fin d → ℝ)) γ)
    (n : ℕ) (x : ℝ≥0) (j : EY) :
    J M i β (fun c => c ^ γ / γ) (fun c => c ^ γ / γ) n x j =
      ((dReg M i β γ n j * (x : ℝ) ^ γ : ℝ) : EReal) := by
  obtain ⟨πs, -, hadm, hval⟩ := D_opt_policy M i hi β hβ0 hNA hint γ hγ0 hγ1 αstar hopt n
  unfold J valueFunction
  apply le_antisymm
  · exact iSup₂_le (fun π hπ => D_upper M i hi β hβ0 hNA hint γ hγ0 hγ1 αstar hopt n π hπ x j)
  · rw [← hval x j]
    exact le_iSup₂_of_le πs hadm le_rfl
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
theorem E_fin_mono {m : ℕ} {α : Type*} [Preorder α] (f : Fin m → α)
    (h : ∀ j : Fin m, ∀ hj : j.val + 1 < m, f j ≤ f ⟨j.val + 1, hj⟩) : Monotone f := by
  cases m with
  | zero => intro a; exact a.elim0
  | succ m =>
    refine Fin.monotone_iff_le_succ.2 (fun i => ?_)
    have := h (Fin.castSucc i) (by simp)
    convert this using 2
    exact Fin.ext (by simp)
theorem E_main {m : ℕ} (M : RegimeMarket (Fin m) 1) (i : ℝ) (hi : 0 ≤ i)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hR : ∀ j, ∀ᵐ z ∂(M.Q j : Measure (Fin 1 → ℝ)), ∀ k, -1 < z k)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin 1 → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin 1 → ℝ)))
    (hsupp : ∀ j k,
      (M.Q j : Measure (Fin 1 → ℝ)).support = (M.Q k : Measure (Fin 1 → ℝ)).support)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hmono : IsStochMonotone M.p)
    (hicv : ∀ j : Fin m, ∀ h : j.val + 1 < m,
      IcvLE ((M.Q j : Measure (Fin 1 → ℝ)).map (fun z => z 0))
        ((M.Q ⟨j.val + 1, h⟩ : Measure (Fin 1 → ℝ)).map (fun z => z 0)))
    (αstar : Fin m → Fin 1 → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ)
    (hnn : ∀ j, 0 ≤ αstar j 0) :
    ((∀ n (x : ℝ≥0),
        Monotone (fun j => J M i β (fun c => c ^ γ / γ) (fun c => c ^ γ / γ) n x j)) ∧
      ∀ n (x : ℝ≥0), Antitone (fun j => (x : ℝ) * (γ * dReg M i β γ n j) ^ (-(1 - γ)⁻¹))) ∧
    ((∀ j, ∀ α ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)),
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ → α = αstar j) →
      ∀ n (x : ℝ≥0), Monotone (fun j =>
        ((x : ℝ) - (x : ℝ) * (γ * dReg M i β γ n j) ^ (-(1 - γ)⁻¹)) * αstar j 0)) := by
  have hfin : ∀ j, powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ ≠ ∞ := fun j =>
    powerValue_ne_top_of_opt _ (hint j) γ hγ0 hγ1 (αstar j) (hopt j).1 (hopt j).2
  have hv : Monotone (fun j : Fin m => (powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ).toReal) := by
    apply E_fin_mono
    intro j h
    exact ENNReal.toReal_mono (hfin _) (powerValue_mono_of_icv _ _ (hint j) (hint _)
      (hsupp _ _) γ hγ0 hγ1 (αstar j) (hopt j).1 (hopt j).2 (hnn j) (hicv j h))
  have hgd : ∀ n j, 1 ≤ γ * dReg M i β γ n j := fun n j =>
    one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 n j
  have hdpos : ∀ n j, 0 < dReg M i β γ n j := fun n j => by
    have := hgd n j
    by_contra h
    push Not at h
    nlinarith
  have hδ : 0 ≤ (1 - γ)⁻¹ := (inv_pos.2 (by linarith)).le
  have hd : ∀ n, Monotone (dReg M i β γ n) := by
    intro n
    induction n with
    | zero => intro a b _; exact le_refl _
    | succ n ih =>
      intro a b hab
      show (γ ^ (-(1 - γ)⁻¹) + (β * (1 + i) ^ γ *
          (powerValue (M.Q a : Measure (Fin 1 → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
        (∑ k, M.p a k * dReg M i β γ n k) ^ (1 - γ)⁻¹) ^ (1 - γ) ≤
        (γ ^ (-(1 - γ)⁻¹) + (β * (1 + i) ^ γ *
          (powerValue (M.Q b : Measure (Fin 1 → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
        (∑ k, M.p b k * dReg M i β γ n k) ^ (1 - γ)⁻¹) ^ (1 - γ)
      have h1i : 0 < 1 + i := by linarith
      have hK0 : 0 ≤ β * (1 + i) ^ γ * (powerValue (M.Q a : Measure (Fin 1 → ℝ)) γ).toReal := by
        positivity
      have hK : β * (1 + i) ^ γ * (powerValue (M.Q a : Measure (Fin 1 → ℝ)) γ).toReal ≤
          β * (1 + i) ^ γ * (powerValue (M.Q b : Measure (Fin 1 → ℝ)) γ).toReal :=
        mul_le_mul_of_nonneg_left (hv hab) (by positivity)
      have hD0 : 0 ≤ ∑ k, M.p a k * dReg M i β γ n k :=
        Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg a k) (hdpos n k).le)
      have hD : ∑ k, M.p a k * dReg M i β γ n k ≤ ∑ k, M.p b k * dReg M i β γ n k :=
        hmono _ ih hab
      have hA0 : 0 ≤ γ ^ (-(1 - γ)⁻¹) + (β * (1 + i) ^ γ *
          (powerValue (M.Q a : Measure (Fin 1 → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
        (∑ k, M.p a k * dReg M i β γ n k) ^ (1 - γ)⁻¹ := by positivity
      refine Real.rpow_le_rpow hA0 ?_ (by linarith)
      gcongr
  refine ⟨⟨fun n x => ?_, fun n x => ?_⟩, fun huniq n x => ?_⟩
  · intro a b hab
    simp only [D_J_eq M i hi β hβ0 hNA hint γ hγ0 hγ1 αstar hopt]
    exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right (hd n hab) (by positivity))
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [hgd n a])
      (mul_le_mul_of_nonneg_left (hd n hab) hγ0.le) (by linarith)) x.2
  · have hα : Monotone (fun j => αstar j 0) := by
      apply E_fin_mono
      intro j h
      exact BauerleRiederMDP.RegimeSwitching.theorem_4_4_4 M hR hNA hint hsupp γ hγ0 hγ1 αstar
        hopt huniq j ⟨j.val + 1, h⟩ (hicv j h) (hnn _)
    intro a b hab
    have hc : ∀ j, (γ * dReg M i β γ n j) ^ (-(1 - γ)⁻¹) ≤ 1 := fun j =>
      Real.rpow_le_one_of_one_le_of_nonpos (hgd n j) (by linarith)
    have hca : (γ * dReg M i β γ n b) ^ (-(1 - γ)⁻¹) ≤ (γ * dReg M i β γ n a) ^ (-(1 - γ)⁻¹) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hgd n a])
        (mul_le_mul_of_nonneg_left (hd n hab) hγ0.le) (by linarith)
    have hx : (0 : ℝ) ≤ x := x.2
    refine mul_le_mul ?_ (hα hab) (hnn a) ?_
    · nlinarith
    · nlinarith [hc b]
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BauerleRiederMDP.RegimeSwitching

theorem solution {m : ℕ} (M : RegimeMarket (Fin m) 1) (i : ℝ) (hi : 0 ≤ i)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hR : ∀ j, ∀ᵐ z ∂(M.Q j : Measure (Fin 1 → ℝ)), ∀ k, -1 < z k)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin 1 → ℝ)))
    (hint : ∀ j, Integrable (fun z : Fin 1 → ℝ => ∑ k, |z k|) (M.Q j : Measure (Fin 1 → ℝ)))
    (hsupp : ∀ j k,
      (M.Q j : Measure (Fin 1 → ℝ)).support = (M.Q k : Measure (Fin 1 → ℝ)).support)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hmono : IsStochMonotone M.p)
    (hicv : ∀ j : Fin m, ∀ h : j.val + 1 < m,
      IcvLE ((M.Q j : Measure (Fin 1 → ℝ)).map (fun z => z 0))
        ((M.Q ⟨j.val + 1, h⟩ : Measure (Fin 1 → ℝ)).map (fun z => z 0)))
    (αstar : Fin m → Fin 1 → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ)
    (hnn : ∀ j, 0 ≤ αstar j 0) :
    ((∀ n (x : ℝ≥0),
        Monotone (fun j => J M i β (fun c => c ^ γ / γ) (fun c => c ^ γ / γ) n x j)) ∧
      ∀ n (x : ℝ≥0), Antitone (fun j => (x : ℝ) * (γ * dReg M i β γ n j) ^ (-(1 - γ)⁻¹))) ∧
    ((∀ j, ∀ α ∈ admFrac (M.Q j : Measure (Fin 1 → ℝ)),
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(M.Q j : Measure (Fin 1 → ℝ)) =
          powerValue (M.Q j : Measure (Fin 1 → ℝ)) γ → α = αstar j) →
      ∀ n (x : ℝ≥0), Monotone (fun j =>
        ((x : ℝ) - (x : ℝ) * (γ * dReg M i β γ n j) ^ (-(1 - γ)⁻¹)) * αstar j 0)) :=
  BauerleRiederMDP.RegimeSwitching.P.E_main M i hi β hβ0 hβ1 hR hNA hint hsupp γ hγ0 hγ1 hmono hicv
    αstar hopt hnn
