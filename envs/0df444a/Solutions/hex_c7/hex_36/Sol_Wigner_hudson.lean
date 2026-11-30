-- Prove2me | solution 1 for Wigner.hudson
-- status  : ACCEPTED   (disprove)
-- author  : @Glitzy
-- created : 2026-11-27T15:16:33.132615+00:00
-- url     : https://prove2.me/submissions/5e744ad1-5cf7-4418-bd9f-69cc866861be

import Mathlib
import Definitions.hex_c5.hex_6e.Def_wigner

open MeasureTheory Filter Topology
open scoped Pointwise
open ComplexConjugate

namespace HudsonSol

/-- The phase character attached to a `ℚ`-linear functional `f : ℝ → ℚ`. -/
noncomputable def chi (f : ℝ →ₗ[ℚ] ℚ) (y : ℝ) : ℂ :=
  Complex.exp (-2 * ((f y : ℚ) : ℂ) * Complex.I)

theorem chi_sub (f : ℝ →ₗ[ℚ] ℚ) (s t : ℝ) : chi f (s - t) = chi f s / chi f t := by
  unfold chi
  rw [← Complex.exp_sub, map_sub]
  congr 1
  push_cast
  ring

/-- The character of a nonzero `ℚ`-linear functional is not almost everywhere measurable. -/
theorem chi_not_aesm (f : ℝ →ₗ[ℚ] ℚ) (v : ℝ) (hv : f v ≠ 0) :
    ¬ AEStronglyMeasurable (chi f) volume := by
  intro h
  let g := h.mk (chi f)
  have hgm : Measurable g := h.stronglyMeasurable_mk.measurable
  have hae : chi f =ᵐ[volume] g := h.ae_eq_mk
  obtain ⟨N, hNsub, hNmeas, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hoff : ∀ y, y ∉ N → chi f y = g y := by
    intro y hy
    by_contra hne
    exact hy (hNsub hne)
  let E : ℚ → Set ℝ := fun q =>
    (g ⁻¹' {Complex.exp (-2 * (q : ℂ) * Complex.I)} ∩ Set.Icc 0 1) \ N
  have hEm : ∀ q, MeasurableSet (E q) := fun q =>
    ((hgm (measurableSet_singleton _)).inter measurableSet_Icc).diff hNmeas
  have hcover : Set.Icc (0 : ℝ) 1 \ N ⊆ ⋃ q, E q := by
    intro y hy
    refine Set.mem_iUnion.2 ⟨f y, ⟨⟨?_, hy.1⟩, hy.2⟩⟩
    show g y = Complex.exp (-2 * ((f y : ℚ) : ℂ) * Complex.I)
    rw [← hoff y hy.2]
    rfl
  have hpos : ∃ q, 0 < volume (E q) := by
    by_contra hcon
    push Not at hcon
    have h0 : volume (⋃ q, E q) = 0 :=
      measure_iUnion_null fun q => le_antisymm (hcon q) bot_le
    have h1 : volume (Set.Icc (0 : ℝ) 1 \ N) = 0 := measure_mono_null hcover h0
    have h2 : volume (Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) 1 \ N) + volume N := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro y hy
      by_cases hyN : y ∈ N
      · exact Or.inr hyN
      · exact Or.inl ⟨hy, hyN⟩
    rw [h1, hNnull, Real.volume_Icc] at h2
    simp at h2
  obtain ⟨q, hq⟩ := hpos
  have hfin : volume (E q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun y hy => hy.1.2 : E q ⊆ Set.Icc (0 : ℝ) 1))
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hnhds : E q - E q ∈ 𝓝 (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume (E q) (hEm q) hq hfin
  have hone : ∀ y ∈ E q - E q, chi f y = 1 := by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    have hs' : chi f s = Complex.exp (-2 * (q : ℂ) * Complex.I) := by
      rw [hoff s hs.2]; exact hs.1.1
    have ht' : chi f t = Complex.exp (-2 * (q : ℂ) * Complex.I) := by
      rw [hoff t ht.2]; exact ht.1.1
    rw [chi_sub, hs', ht', div_self (Complex.exp_ne_zero _)]
  have htend : Tendsto (fun n : ℕ => v / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat v
  have hev : ∀ᶠ n : ℕ in atTop, v / (n : ℝ) ∈ E q - E q := htend.eventually hnhds
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_gt_atTop ⌈|((f v : ℚ) : ℝ)|⌉₊)).exists
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℕ) ≤ ⌈|((f v : ℚ) : ℝ)|⌉₊ := Nat.zero_le _
    exact_mod_cast lt_of_le_of_lt this hn2
  have hnbig : |((f v : ℚ) : ℝ)| < n := by
    have := Nat.lt_of_ceil_lt hn2
    exact this
  have hfn : f (v / (n : ℝ)) = f v / (n : ℚ) := by
    have e : v / (n : ℝ) = ((n : ℚ)⁻¹ : ℚ) • v := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [e, map_smul, smul_eq_mul]
    ring
  have h1 := hone _ hn1
  unfold chi at h1
  rw [hfn, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have him := congrArg Complex.im hk
  have hreal : -2 * (((f v : ℚ) : ℝ) / n) = k * (2 * Real.pi) := by
    have e1 : (-2 * ((f v / (n : ℚ) : ℚ) : ℂ) * Complex.I).im = -2 * (((f v : ℚ) : ℝ) / n) := by
      have : ((f v / (n : ℚ) : ℚ) : ℂ) = (((((f v : ℚ) : ℝ) / n : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [this]
      simp
    have e2 : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = k * (2 * Real.pi) := by
      have : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((((k : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this]
      simp
    rw [e1, e2] at him
    exact him
  have hfv : ((f v : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hv
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hreal
    rcases hreal with h | h
    · exact hv h
    · exact hnpos.ne' (by exact_mod_cast h)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  have habs : |((f v : ℚ) : ℝ)| = |(k : ℝ)| * Real.pi * n := by
    have h3 : ((f v : ℚ) : ℝ) = -(k * Real.pi * n) := by
      field_simp at hreal
      linarith
    rw [h3, abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnpos]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have : (n : ℝ) ≤ |((f v : ℚ) : ℝ)| := by
    rw [habs]
    nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ Real.pi * n)]
  linarith

/-- Normalising constant: `c0 ^ 2 = 1 / √π`. -/
noncomputable def c0 : ℝ := (Real.sqrt (Real.sqrt Real.pi))⁻¹

theorem c0_pos : 0 < c0 := by
  unfold c0
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  exact inv_pos.2 (Real.sqrt_pos.2 this)

theorem c0_sq : c0 ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
  unfold c0
  rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- The counterexample: a Gaussian modulus with a non-measurable phase. -/
noncomputable def psi (f : ℝ →ₗ[ℚ] ℚ) (y : ℝ) : ℂ :=
  (c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ) + (((f y : ℚ) : ℝ) : ℂ) * Complex.I)

theorem psi_norm (f : ℝ →ₗ[ℚ] ℚ) (y : ℝ) : ‖psi f y‖ = c0 * Real.exp (-(y ^ 2) / 2) := by
  unfold psi
  have hre : (((-(y ^ 2) / 2 : ℝ) : ℂ) + (((f y : ℚ) : ℝ) : ℂ) * Complex.I).re = -(y ^ 2) / 2 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c0_pos.le, Complex.norm_exp, hre]

theorem psi_normalised (f : ℝ →ₗ[ℚ] ℚ) : ∫ y, ‖psi f y‖ ^ 2 = 1 := by
  have h : ∀ y : ℝ, ‖psi f y‖ ^ 2 = c0 ^ 2 * Real.exp (-1 * y ^ 2) := by
    intro y
    rw [psi_norm, mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp only [h]
  rw [integral_const_mul, integral_gaussian, c0_sq, div_one]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'

/-- The Wigner integrand of `psi` is a nowhere-vanishing continuous function times `chi`. -/
theorem integrand_eq (f : ℝ →ₗ[ℚ] ℚ) (x p y : ℝ) :
    Wigner.wignerIntegrand (psi f) 1 x p y =
      ((c0 ^ 2 : ℝ) : ℂ) * Complex.exp (((-((x + y) ^ 2) / 2 - (x - y) ^ 2 / 2 : ℝ) : ℂ) +
        ((2 * p * y / 1 : ℝ) : ℂ) * Complex.I) * chi f y := by
  unfold Wigner.wignerIntegrand psi chi
  rw [map_mul, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  have hadd : f (x + y) = f x + f y := map_add f x y
  have hsub : f (x - y) = f x - f y := map_sub f x y
  rw [hadd, hsub]
  have e : ∀ A B C D E : ℂ, (c0 : ℂ) * Complex.exp A * ((c0 : ℂ) * Complex.exp B) * Complex.exp C =
      ((c0 ^ 2 : ℝ) : ℂ) * Complex.exp D * Complex.exp E ↔
      (c0 : ℂ) ^ 2 * Complex.exp (A + B + C) = (c0 : ℂ) ^ 2 * Complex.exp (D + E) := by
    intro A B C D E
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]
    push_cast
    constructor <;> intro h <;> linear_combination h
  rw [e]
  congr 2
  push_cast
  ring

theorem wigner_psi (f : ℝ →ₗ[ℚ] ℚ) (v : ℝ) (hv : f v ≠ 0) (x p : ℝ) :
    Wigner.wigner (psi f) 1 x p = 0 := by
  have hnot : ¬ Integrable (fun y => Wigner.wignerIntegrand (psi f) 1 x p y) volume := by
    intro hint
    apply chi_not_aesm f v hv
    have hG : Continuous fun y : ℝ => (((c0 ^ 2 : ℝ) : ℂ) *
        Complex.exp (((-((x + y) ^ 2) / 2 - (x - y) ^ 2 / 2 : ℝ) : ℂ) +
          ((2 * p * y / 1 : ℝ) : ℂ) * Complex.I))⁻¹ := by
      refine Continuous.inv₀ (by fun_prop) fun y => ?_
      exact mul_ne_zero (by exact_mod_cast (pow_pos c0_pos 2).ne') (Complex.exp_ne_zero _)
    have h := hint.aestronglyMeasurable.mul hG.aestronglyMeasurable
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    show Wigner.wignerIntegrand (psi f) 1 x p y * _ = chi f y
    rw [integrand_eq]
    have hne : ((c0 ^ 2 : ℝ) : ℂ) *
        Complex.exp (((-((x + y) ^ 2) / 2 - (x - y) ^ 2 / 2 : ℝ) : ℂ) +
          ((2 * p * y / 1 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos c0_pos 2).ne') (Complex.exp_ne_zero _)
    rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  unfold Wigner.wigner Wigner.wignerIntegral
  rw [integral_undef hnot]
  simp

/-- `psi` is not almost everywhere equal to any continuous function. -/
theorem psi_not_ae_continuous (f : ℝ →ₗ[ℚ] ℚ) (v : ℝ) (hv : f v ≠ 0) (F : ℝ → ℂ)
    (hF : Continuous F) (hae : ∀ᵐ y ∂volume, psi f y = F y) : False := by
  apply chi_not_aesm f v hv
  have hpsi : AEStronglyMeasurable (psi f) volume :=
    hF.aestronglyMeasurable.congr (hae.mono fun y hy => hy.symm)
  have hD : Continuous fun y : ℝ =>
      ((c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ)))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun y => ?_
    exact mul_ne_zero (by exact_mod_cast c0_pos.ne') (Complex.exp_ne_zero _)
  have hu : AEStronglyMeasurable (fun y : ℝ =>
      psi f y * ((c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ)))⁻¹) volume :=
    hpsi.mul hD.aestronglyMeasurable
  have hc := Complex.continuous_conj.comp_aestronglyMeasurable hu
  refine (hc.mul hc).congr (Filter.Eventually.of_forall fun y => ?_)
  show conj (psi f y * ((c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ)))⁻¹) *
      conj (psi f y * ((c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ)))⁻¹) = chi f y
  have hu_eq : psi f y * ((c0 : ℂ) * Complex.exp (((-(y ^ 2) / 2 : ℝ) : ℂ)))⁻¹ =
      Complex.exp ((((f y : ℚ) : ℝ) : ℂ) * Complex.I) := by
    unfold psi
    rw [Complex.exp_add]
    have h1 : (c0 : ℂ) ≠ 0 := by exact_mod_cast c0_pos.ne'
    have h2 := Complex.exp_ne_zero (((-(y ^ 2) / 2 : ℝ) : ℂ))
    field_simp
  rw [hu_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  unfold chi
  congr 1
  push_cast
  ring

end HudsonSol

open HudsonSol

theorem solution : ¬ (∀ {ψ : ℝ → ℂ} {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hnorm : ∫ y, ‖ψ y‖ ^ 2 = 1)
    (hW : ∀ x p, 0 ≤ Wigner.wigner ψ ℏ x p),
    ∃ a b c : ℂ, 0 < Complex.re a ∧
      ∀ᵐ y ∂volume, ψ y = Complex.exp (-(a * (y : ℂ) ^ 2) + b * (y : ℂ) + c)) := by
  intro H
  obtain ⟨f, hf, -⟩ := Submodule.exists_le_ker_of_notMem
    (K := ℚ) (V := ℝ) (p := ⊥) (v := (1 : ℝ)) (by simp)
  obtain ⟨a, b, c, -, hae⟩ := H (ψ := psi f) (ℏ := 1) one_pos (psi_normalised f)
    (fun x p => (wigner_psi f 1 hf x p).ge)
  exact psi_not_ae_continuous f 1 hf _ (by fun_prop) hae
