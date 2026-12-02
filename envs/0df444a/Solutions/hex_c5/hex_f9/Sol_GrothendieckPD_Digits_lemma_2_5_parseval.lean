-- Prove2me | solution 1 for GrothendieckPD.Digits.lemma_2_5_parseval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T16:20:54.369993+00:00
-- url     : https://prove2.me/submissions/9b5e88f3-d134-4f9f-847e-34796ce967c1

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames

open MeasureTheory ProbabilityTheory GrothendieckPD.Digits
open scoped BigOperators InnerProductSpace

namespace Lemma25Parseval

noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

lemma integral_gamma1 (f : ℝ → ℝ) :
    ∫ x, f x ∂gamma1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  simpa [gamma1, smul_eq_mul] using
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (hv := by norm_num) (f := f)

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold gaussianPDFReal
  simp [neg_div]

lemma derivative_hermite (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, ih]
    rw [Polynomial.hermite_succ n]
    push_cast; ring

lemma hasDerivAt_hermite_exp (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y => -Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun y => Polynomial.aeval y (Polynomial.hermite n))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    have := Polynomial.hasDerivAt_aeval (Polynomial.hermite n) x
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have h2 : HasDerivAt (fun y => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2).fun_neg
      have hval : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by push_cast; ring
      rwa [hval] at h
    simpa [mul_comm] using hpoly.exp
  have hval : -(Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) * Real.exp (-(x ^ 2 / 2)) +
      -(Polynomial.aeval x (Polynomial.hermite n)) * (-x * Real.exp (-(x ^ 2 / 2))) =
      Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) := by
    rw [Polynomial.hermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X]; ring
  rw [← hval]
  exact h1.fun_neg.fun_mul h2

lemma integrable_pow_mul_exp_neg_sq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hx), Real.rpow_natCast]
  have hIic : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Iic 0) := by
    have hneg : IntegrableOn (fun x : ℝ => |-x| ^ k * Real.exp (-a * (-x) ^ 2)) (Set.Ici 0) := by
      have h1 : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ici
      simp [abs_neg]
    have hcomp := hneg.comp_neg
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext x; simp
    simpa [hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integrable_poly_mul_exp (p : Polynomial ℝ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-a * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_add, add_mul]
  | monomial n c =>
    have h1 : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) :=
      integrable_pow_mul_exp_neg_sq a ha n
    refine (h1.const_mul |c|).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Polynomial.continuous _).mul (by fun_prop)).aestronglyMeasurable
    · simp only [Polynomial.eval_monomial, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      ring_nf; exact le_rfl

lemma integrable_hermite_exp (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have h := integrable_poly_mul_exp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]

lemma integrable_psi_mul_psi_pdf (m n : ℕ) :
    Integrable (fun x : ℝ => psi m x * psi n x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_poly_mul_exp
    ((Polynomial.hermite m).map (Int.castRingHom ℝ) * (Polynomial.hermite n).map (Int.castRingHom ℝ))
    (1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [psi, gaussianPDFReal_std, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map]
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap]; ring_nf

lemma integral_hermite_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [integral_gamma1]
  have hint : Integrable (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) :=
    (integrable_hermite_exp k).neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])
  have h0 : ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_hermite_exp k) (integrable_hermite_exp (k + 1)) hint
  calc
    ∫ x, gaussianPDFReal 0 1 x * Polynomial.aeval x (Polynomial.hermite (k + 1))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
    _ = 0 := by rw [h0, mul_zero]

lemma integral_poly_mul_hermite_succ (p : Polynomial ℝ) (k : ℕ) :
    ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) ∂gamma1 =
      ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) ∂gamma1 := by
  rw [integral_gamma1, integral_gamma1]
  suffices h : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
      (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
      Real.exp (-(x ^ 2 / 2)) = 0 by
    have h1 : Integrable (fun x => p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have h2 : Integrable (fun x => (Polynomial.derivative p).eval x *
        Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have hsub : ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2)) =
        ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) := by
      have h' := integral_sub h1 h2
      have h'' : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) = 0 := by
        simpa [sub_mul] using h
      linarith
    calc
      ∫ x, gaussianPDFReal 0 1 x * (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) := by
            rw [hsub]
      _ = ∫ x, gaussianPDFReal 0 1 x * ((Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => p.eval x * (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)))) ?_ ?_ ?_
  · intro x
    have hA : HasDerivAt (fun y => p.eval y) ((Polynomial.derivative p).eval x) x := p.hasDerivAt x
    have hB := hasDerivAt_hermite_exp k x
    have hval : (Polynomial.derivative p).eval x *
        (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) +
        p.eval x * (Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) =
        (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
          Real.exp (-(x ^ 2 / 2)) := by ring
    rw [← hval]
    exact hA.fun_mul hB
  · have := integrable_poly_mul_exp
      (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ) -
        Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      div_eq_mul_inv, mul_comm]
  · have := (integrable_poly_mul_exp
      (p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).neg
    refine this.congr (ae_of_all _ fun x => ?_)
    have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
    simp only [Pi.neg_apply, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      hmap, neg_mul, mul_neg]
    ring_nf

lemma integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite m) *
      Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 =
      if m = n then (m.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, mul_one]
    cases m with
    | zero => simp [Polynomial.hermite_zero, gamma1]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact integral_hermite_eq_zero (m + 1) (by omega)
  | succ n ih =>
    have hstep := integral_poly_mul_hermite_succ ((Polynomial.hermite m).map (Int.castRingHom ℝ)) n
    have hcast : ∀ (r : ℕ) (x : ℝ), ((Polynomial.hermite r).map (Int.castRingHom ℝ)).eval x =
        Polynomial.aeval x (Polynomial.hermite r) := fun r x => by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    simp_rw [hcast m] at hstep
    rw [hstep]
    cases m with
    | zero => simp [Polynomial.hermite_zero]
    | succ m =>
      have hder : Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.C_eq_natCast]
      rw [hder]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hcast m, mul_assoc]
      rw [integral_const_mul, ih m]
      by_cases hmn : m = n
      · subst hmn; simp [Nat.factorial_succ]
      · simp [hmn]

lemma integral_psi_mul_psi_pdf (m n : ℕ) :
    ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x = if m = n then 1 else 0 := by
  have h1 : ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x =
      ∫ x, psi m x * psi n x ∂gamma1 := by
    rw [integral_gamma1]; congr 1; ext x; ring
  rw [h1]
  unfold psi
  have h : (fun x => Polynomial.aeval x (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) *
      (Polynomial.aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ))) =
      fun x => (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite m) * Polynomial.aeval x (Polynomial.hermite n)) := by
    ext x; ring
  rw [h, integral_const_mul, integral_hermite_mul_hermite]
  split_ifs with hmn
  · subst hmn
    rw [Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · simp

noncomputable def psiVec {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, psi (α i) (x i)

noncomputable def hhat {n : ℕ} (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) : ℝ :=
  GrothendieckLB.gaussExp fun x => f x * psiVec α x

lemma measurable_psiVec {n : ℕ} (α : Fin n → ℕ) : Measurable (psiVec α) := by
  unfold psiVec psi
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ((Polynomial.continuous_aeval _).measurable.div_const _).comp (measurable_pi_apply i)

lemma measurable_pdfProd (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

lemma pdfProd_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

lemma gaussMeasure_eq_withDensity (n : ℕ) :
    gaussMeasure n = volume.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold gaussMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) x =
        ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i0, hi0⟩ := hx
      have h0 : (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (Set.indicator_of_notMem hi0 _)
      rw [h0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    Integrable.fin_nat_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t)
      (μ := fun _ => (volume : Measure ℝ)) fun i =>
      (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn_prod : 0 ≤ᵐ[volume] (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg 0 1 t) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
    integral_fin_nat_prod_volume_eq_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun t =>
      Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 1).indicator (hs i))
    (ae_of_all _ fun t => Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  congr 1; ext t
  by_cases ht : t ∈ s i
  · simp [ht, gaussianPDF_def]
  · simp [ht]

lemma integral_gaussMeasure_eq_gaussExp {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    ∫ x, F x ∂gaussMeasure n = GrothendieckLB.gaussExp F := by
  rw [gaussMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold GrothendieckLB.gaussExp
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), smul_eq_mul, mul_comm]

lemma integrable_psiVec_mul_psiVec_pdf {n : ℕ} (α β : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h]
  exact Integrable.fin_nat_prod (fun i => integrable_psi_mul_psi_pdf (α i) (β i))

lemma gaussExp_psiVec_mul_psiVec {n : ℕ} (α β : Fin n → ℕ) :
    GrothendieckLB.gaussExp (fun x => psiVec α x * psiVec β x) = if α = β then 1 else 0 := by
  unfold GrothendieckLB.gaussExp
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h, integral_fin_nat_prod_volume_eq_prod
    (f := fun i t => psi (α i) t * psi (β i) t * gaussianPDFReal 0 1 t)]
  simp_rw [integral_psi_mul_psi_pdf]
  by_cases hab : α = β
  · subst hab; simp
  · rw [if_neg hab]
    have hex : ∃ i, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

instance instIsProbGaussMeasure (n : ℕ) : IsProbabilityMeasure (gaussMeasure n) := by
  unfold gaussMeasure
  infer_instance

lemma memLp_psiVec {n : ℕ} (α : Fin n → ℕ) : MemLp (psiVec α) 2 (gaussMeasure n) := by
  rw [memLp_two_iff_integrable_sq (measurable_psiVec α).aestronglyMeasurable]
  rw [gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_psiVec_mul_psiVec_pdf α α).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), sq]

lemma memLp_signFn {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : GrothendieckLB.IsSignFn f) :
    MemLp f 2 (gaussMeasure n) := by
  refine MemLp.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rcases hf.2 x with h | h <;> simp [h]

lemma coeff_eq_sum_hhat {n : ℕ} (m : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    coeff m f g = ∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat g α := by
  unfold coeff GrothendieckLB.pmInner hhat psiVec psi GrothendieckLB.gaussExp
  refine Finset.sum_congr rfl fun α _ => ?_
  have hprod_sqrt : ∀ (h : (Fin n → ℝ) → ℝ),
      (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
        ∏ i, gaussianPDFReal 0 1 (x i)) =
      (∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
        (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, gaussianPDFReal 0 1 (x i)) := by
    intro h
    rw [← integral_const_mul]
    congr 1; ext x; rw [Finset.prod_div_distrib]; ring
  rw [hprod_sqrt f, hprod_sqrt g]
  have hsq : (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) ^ 2 = ∏ i : Fin n, ((α i).factorial : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  calc
    ((∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i)) *
      (∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i))) / ∏ i, ((α i).factorial : ℝ)
        = ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) *
          ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) := by
          rw [← hsq]; ring

/-- Every 1D monomial `x^k` is a finite linear combination of `psi j x` for `j ≤ k`. -/
lemma pow_eq_sum_psi (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ, x ^ k = ∑ j ∈ Finset.range (k + 1), c j * psi j x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff : ∀ r : ℕ, (Polynomial.hermite r).coeff r = 1 ∧ (Polynomial.hermite r).natDegree = r := by
      intro r
      induction r with
      | zero => simp [Polynomial.hermite_zero]
      | succ r ihr =>
        have hmon : (Polynomial.hermite r).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, ihr.2, ihr.1]
        have hdeg_der : (Polynomial.derivative (Polynomial.hermite r)).natDegree < r + 1 := by
          by_cases hr0 : r = 0
          · subst hr0; simp [Polynomial.hermite_zero]
          · have hlt := Polynomial.natDegree_derivative_lt (p := Polynomial.hermite r) (by omega)
            omega
        have hdeg_X : (Polynomial.X * Polynomial.hermite r).natDegree = r + 1 := by
          rw [Polynomial.natDegree_X_mul hmon.ne_zero, ihr.2]
        have hdeg : (Polynomial.hermite (r + 1)).natDegree = r + 1 := by
          rw [Polynomial.hermite_succ, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdeg_X]
        have hlead : (Polynomial.hermite (r + 1)).coeff (r + 1) = 1 := by
          rw [Polynomial.hermite_succ, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ihr.1,
            Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_der, sub_zero]
        exact ⟨hlead, hdeg⟩
    have hpow_expr : ∀ x : ℝ,
        x ^ k = Real.sqrt (k.factorial : ℝ) * psi k x -
          ∑ j ∈ Finset.range k, ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
      intro x
      have hpsi : Real.sqrt (k.factorial : ℝ) * psi k x = Polynomial.aeval x (Polynomial.hermite k) := by
        unfold psi
        rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
      have heval : Polynomial.aeval x (Polynomial.hermite k) =
          ∑ j ∈ Finset.range (k + 1), ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℝ) (x := x) (n := k + 1)
          (by rw [(hcoeff k).2]; omega)]
        simp only [eq_intCast]
      rw [hpsi, heval, Finset.sum_range_succ, (hcoeff k).1]
      simp only [Int.cast_one, one_mul]
      ring
    choose d hd using fun j (hj : j < k) => ih j hj
    let c : ℕ → ℝ := fun r =>
      (if r = k then Real.sqrt (k.factorial : ℝ) else 0) -
        ∑ j ∈ (Finset.range k).attach,
          if r ≤ j.1 then ((Polynomial.hermite k).coeff j.1 : ℝ) * d j.1 (Finset.mem_range.mp j.2) r else 0
    refine ⟨c, fun x => ?_⟩
    rw [hpow_expr x]
    have hsum1 : ∑ r ∈ Finset.range (k + 1),
        (if r = k then Real.sqrt (k.factorial : ℝ) else 0) * psi r x =
        Real.sqrt (k.factorial : ℝ) * psi k x := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; simp [hrk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hsum2 : ∑ r ∈ Finset.range (k + 1),
        (∑ j ∈ (Finset.range k).attach,
          if r ≤ j.1 then ((Polynomial.hermite k).coeff j.1 : ℝ) * d j.1 (Finset.mem_range.mp j.2) r else 0) *
          psi r x =
        ∑ j ∈ Finset.range k, ((Polynomial.hermite k).coeff j : ℝ) * x ^ j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_attach (Finset.range k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjlt : j.1 < k := Finset.mem_range.mp j.2
      rw [hd j.1 hjlt x, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j.1 + 1 ≤ k + 1))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hle : r ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp [hle, mul_assoc]
      · intro r _ hrn
        have hgt : ¬ r ≤ j.1 := by simp only [Finset.mem_range] at hrn; omega
        simp [hgt]
    simp only [c, sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]

lemma integrable_exp_abs_gauss1 (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (a * |t|) * gaussianPDFReal 0 1 t) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (a * t) * Real.exp (-(t ^ 2 / 2))) := by
    have hbase := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hbase.comp_sub_right a).const_mul (Real.exp (a ^ 2 / 2))
    refine hcomp.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h2 : Integrable (fun t : ℝ => Real.exp (-a * t) * Real.exp (-(t ^ 2 / 2))) := by
    have hbase := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hbase.comp_sub_right (-a)).const_mul (Real.exp (a ^ 2 / 2))
    refine hcomp.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  refine ((h1.add h2).const_mul (Real.sqrt (2 * Real.pi))⁻¹).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (a * |t|)).mul
      (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg 0 1 t)),
      gaussianPDFReal_std]
    have hle : Real.exp (a * |t|) ≤ Real.exp (a * t) + Real.exp (-a * t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-a * t)]
      · rw [abs_of_nonpos ht]; have : a * (-t) = -a * t := by ring
        rw [this]; linarith [Real.exp_pos (a * t)]
    have hexp_nn : 0 ≤ Real.exp (-(t ^ 2 / 2)) := (Real.exp_pos _).le
    have hpi_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hmul : Real.exp (a * |t|) * Real.exp (-(t ^ 2 / 2)) ≤
        (Real.exp (a * t) + Real.exp (-a * t)) * Real.exp (-(t ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hle hexp_nn
    calc
      Real.exp (a * |t|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a * |t|) * Real.exp (-(t ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.exp (a * t) + Real.exp (-a * t)) * Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hmul hpi_nn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a * t) * Real.exp (-(t ^ 2 / 2)) +
            Real.exp (-a * t) * Real.exp (-(t ^ 2 / 2))) := by ring

lemma memLp_exp_sum_abs {n : ℕ} (ξ : Fin n → ℝ) :
    MemLp (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|)) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : Fin n → ℝ => Real.exp (∑ i, |ξ i| * |x i|) ^ 2 *
      (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal) =
      fun x => ∏ i, (Real.exp ((2 * |ξ i|) * |x i|) * gaussianPDFReal 0 1 (x i)) := by
    ext x
    rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), sq, ← Real.exp_add, ← two_mul, Finset.mul_sum,
      Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring_nf
  rw [heq]
  exact Integrable.fin_nat_prod (fun i => integrable_exp_abs_gauss1 (2 * |ξ i|))

lemma memLp_monomial {n : ℕ} (α : Fin n → ℕ) :
    MemLp (fun x : Fin n → ℝ => ∏ i, (x i) ^ (α i)) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => ∏ i, (x i) ^ (α i)) := by
    refine Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : Fin n → ℝ => (∏ i, (x i) ^ (α i)) ^ 2 *
      (ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))).toReal) =
      fun x => ∏ i, (((x i) ^ (2 * α i)) * gaussianPDFReal 0 1 (x i)) := by
    ext x
    rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm (α i) 2]
  rw [heq]
  refine Integrable.fin_nat_prod (f := fun i t => t ^ (2 * α i) * gaussianPDFReal 0 1 t)
    (μ := fun _ => (volume : Measure ℝ)) fun i => ?_
  have h := (integrable_poly_mul_exp (Polynomial.X ^ (2 * α i)) (1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, gaussianPDFReal_std]
  ring_nf

lemma memLp_linear_pow {n : ℕ} (ξ : Fin n → ℝ) (k : ℕ) :
    MemLp (fun x : Fin n → ℝ => (∑ i, ξ i * x i) ^ k) 2 (gaussMeasure n) := by
  have hm : Measurable (fun x : Fin n → ℝ => (∑ i, ξ i * x i) ^ k) := by fun_prop
  have hexp := memLp_exp_sum_abs ξ
  have hbound : ∀ x : Fin n → ℝ,
      ‖(∑ i, ξ i * x i) ^ k‖ ≤ (k.factorial : ℝ) * Real.exp (∑ i, |ξ i| * |x i|) := by
    intro x
    have h1 : |∑ i, ξ i * x i| ≤ ∑ i, |ξ i| * |x i| := by
      calc |∑ i, ξ i * x i| ≤ ∑ i, |ξ i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |ξ i| * |x i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
    have hnn : 0 ≤ ∑ i, |ξ i| * |x i| := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) ≤ Real.exp (∑ i, |ξ i| * |x i|) :=
      Real.pow_div_factorial_le_exp _ hnn k
    rw [Real.norm_eq_abs, abs_pow]
    have h3 : |∑ i, ξ i * x i| ^ k ≤ (∑ i, |ξ i| * |x i|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) h1 k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h4 : (∑ i, |ξ i| * |x i|) ^ k ≤ (k.factorial : ℝ) * Real.exp (∑ i, |ξ i| * |x i|) := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    exact h3.trans h4
  refine (hexp.const_mul (k.factorial : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact hbound x

/-- Completeness of multivariate Hermite polynomials in `L²(gaussMeasure n)`:
any `h ∈ L²(γ_n)` orthogonal to every `psiVec α` is `0` a.e. -/
lemma ae_zero_of_ortho_psiVec {n : ℕ} {h : (Fin n → ℝ) → ℝ}
    (hh : MemLp h 2 (gaussMeasure n))
    (hortho : ∀ α : Fin n → ℕ, ∫ x, h x * psiVec α x ∂gaussMeasure n = 0) :
    h =ᵐ[gaussMeasure n] 0 := by
  have hmono : ∀ α : Fin n → ℕ, ∫ x, h x * (∏ i, (x i) ^ (α i)) ∂gaussMeasure n = 0 := by
    intro α
    choose c hc using fun i : Fin n => pow_eq_sum_psi (α i)
    have hprod : ∀ x : Fin n → ℝ,
        ∏ i, (x i) ^ (α i) =
          ∑ β : (i : Fin n) → Fin (α i + 1),
            (∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x := by
      intro x
      have hc' : ∀ i : Fin n, (x i) ^ (α i) = ∑ j : Fin (α i + 1), c i j.1 * psi j.1 (x i) := by
        intro i; rw [hc i (x i), ← Fin.sum_univ_eq_sum_range (f := fun j => c i j * psi j (x i))]
      simp_rw [hc']
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      unfold psiVec
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun β _ => ?_
      have heq : (fun x : Fin n → ℝ => h x * ((∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x)) =
          fun x => (∏ i, c i (β i).1) * (h x * psiVec (fun i => (β i).1) x) := by ext x; ring
      rw [heq, integral_const_mul, hortho (fun i => (β i).1), mul_zero]
    · intro β _
      have heq : (fun x : Fin n → ℝ => h x * ((∏ i, c i (β i).1) * psiVec (fun i => (β i).1) x)) =
          fun x => (∏ i, c i (β i).1) * (h x * psiVec (fun i => (β i).1) x) := by ext x; ring
      rw [heq]
      exact (hh.integrable_mul (memLp_psiVec (fun i => (β i).1))).const_mul _
  have hmv : ∀ P : MvPolynomial (Fin n) ℝ,
      Integrable (fun x : Fin n → ℝ => h x * MvPolynomial.eval x P) (gaussMeasure n) ∧
        ∫ x, h x * MvPolynomial.eval x P ∂gaussMeasure n = 0 := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      have heq : (fun x : Fin n → ℝ => h x * MvPolynomial.eval x (MvPolynomial.monomial d a)) =
          fun x => a * (h x * ∏ i, (x i) ^ (d i)) := by
        ext x
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        ring
      rw [heq]
      exact ⟨(hh.integrable_mul (memLp_monomial d)).const_mul a,
        by rw [integral_const_mul, hmono d, mul_zero]⟩
    | add p q hp hq =>
      have heq : (fun x : Fin n → ℝ => h x * MvPolynomial.eval x (p + q)) =
          fun x => h x * MvPolynomial.eval x p + h x * MvPolynomial.eval x q := by
        ext x; rw [map_add, mul_add]
      rw [heq]
      exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]⟩
  have hlin_pow : ∀ (ξ : Fin n → ℝ) (k : ℕ),
      ∫ x, h x * (∑ i, ξ i * x i) ^ k ∂gaussMeasure n = 0 := by
    intro ξ k
    let P : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, MvPolynomial.C (ξ i) * MvPolynomial.X i) ^ k
    have heval : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = (∑ i, ξ i * x i) ^ k := by
      intro x; simp [P]
    simp_rw [← heval]
    exact (hmv P).2
  have hfourier : ∀ ξ : Fin n → ℝ,
      ∫ x, (h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n = 0 := by
    intro ξ
    let F : ℕ → (Fin n → ℝ) → ℂ := fun N x =>
      (h x : ℂ) * ∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
    let bound : (Fin n → ℝ) → ℝ := fun x => |h x| * Real.exp (∑ i, |ξ i| * |x i|)
    have hbound_int : Integrable bound (gaussMeasure n) :=
      hh.norm.integrable_mul (memLp_exp_sum_abs ξ)
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) (gaussMeasure n) := by
      intro N
      have hhC : AEStronglyMeasurable (fun x => (h x : ℂ)) (gaussMeasure n) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable
      have hpolyM : Measurable (fun x : Fin n → ℝ =>
          ∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) := by
        refine Finset.measurable_sum _ fun k _ => ?_
        have hlinM : Measurable (fun x : Fin n → ℝ => ((∑ i, ξ i * x i : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (by fun_prop)
        exact ((measurable_const.mul hlinM).pow_const k).div_const _
      exact hhC.mul hpolyM.aestronglyMeasurable
    have hF_le : ∀ N, ∀ᵐ x ∂gaussMeasure n, ‖F N x‖ ≤ bound x := by
      intro N
      refine ae_of_all _ fun x => ?_
      dsimp only [F, bound]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : ‖∑ k ∈ Finset.range N, (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
          ∑ k ∈ Finset.range N, (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_natCast]
        have habs : |∑ i, ξ i * x i| ≤ ∑ i, |ξ i| * |x i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs k) (Nat.cast_nonneg _)
      have h2 : ∑ k ∈ Finset.range N, (∑ i, |ξ i| * |x i|) ^ k / (k.factorial : ℝ) ≤
          Real.exp (∑ i, |ξ i| * |x i|) := by
        have hnn : 0 ≤ ∑ i, |ξ i| * |x i| := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial _).sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      exact h1.trans h2
    have hF_lim : ∀ᵐ x ∂gaussMeasure n, Filter.Tendsto (fun N => F N x) Filter.atTop
        (nhds ((h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)))) := by
      refine ae_of_all _ fun x => ?_
      have hexp := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).tendsto_sum_nat
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      exact hexp.const_mul (h x : ℂ)
    have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hF_lim
    have hF_zero : ∀ N, ∫ x, F N x ∂gaussMeasure n = 0 := by
      intro N
      dsimp only [F]
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun k _ => ?_
        have hrew : (fun x : Fin n → ℝ =>
            (h x : ℂ) * ((Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) =
            fun x => (Complex.I ^ k / (k.factorial : ℂ)) * (((h x * (∑ i, ξ i * x i) ^ k : ℝ) : ℂ)) := by
          ext x; rw [mul_pow]; push_cast; ring
        have hcomm : ∫ a, ((h a * (∑ i, ξ i * a i) ^ k : ℝ) : ℂ) ∂gaussMeasure n =
            ((∫ a, h a * (∑ i, ξ i * a i) ^ k ∂gaussMeasure n : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm (hh.integrable_mul (memLp_linear_pow ξ k))
        rw [hrew, integral_const_mul, hcomm, hlin_pow ξ k, Complex.ofReal_zero, mul_zero]
      · intro k _
        have hrew : (fun x : Fin n → ℝ =>
            (h x : ℂ) * ((Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))) =
            fun x => (Complex.I ^ k / (k.factorial : ℂ)) * (((h x * (∑ i, ξ i * x i) ^ k : ℝ) : ℂ)) := by
          ext x; rw [mul_pow]; push_cast; ring
        rw [hrew]
        exact (hh.integrable_mul (memLp_linear_pow ξ k)).ofReal.const_mul _
    simp_rw [hF_zero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Split h = h⁺ - h⁻ and apply Measure.ext_of_charFun on EuclideanSpace ℝ (Fin n)
  let hp : (Fin n → ℝ) → ℝ := fun x => max (h x) 0
  let hm : (Fin n → ℝ) → ℝ := fun x => max (-h x) 0
  have hh_int : Integrable h (gaussMeasure n) := hh.integrable one_le_two
  have hhp_int : Integrable hp (gaussMeasure n) := hh_int.pos_part
  have hhm_int : Integrable hm (gaussMeasure n) := hh_int.neg.pos_part
  let μp : Measure (Fin n → ℝ) := (gaussMeasure n).withDensity (fun x => ENNReal.ofReal (hp x))
  let μm : Measure (Fin n → ℝ) := (gaussMeasure n).withDensity (fun x => ENNReal.ofReal (hm x))
  have hμp_fin : IsFiniteMeasure μp :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hhp_int.hasFiniteIntegral
        rw [Real.enorm_eq_ofReal (le_max_right _ _)]⟩
  have hμm_fin : IsFiniteMeasure μm :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hhm_int.hasFiniteIntegral
        rw [Real.enorm_eq_ofReal (le_max_right _ _)]⟩
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv
  let νp : Measure (EuclideanSpace ℝ (Fin n)) := μp.map e
  let νm : Measure (EuclideanSpace ℝ (Fin n)) := μm.map e
  have hνp_fin : IsFiniteMeasure νp := Measure.isFiniteMeasure_map μp e
  have hνm_fin : IsFiniteMeasure νm := Measure.isFiniteMeasure_map μm e
  have hchar : charFun νp = charFun νm := by
    ext ξ
    rw [charFun_apply, charFun_apply]
    rw [integral_map e.measurable.aemeasurable (by fun_prop),
      integral_map e.measurable.aemeasurable (by fun_prop)]
    have hinner : ∀ x : Fin n → ℝ, ⟪e x, ξ⟫_ℝ = ∑ i, ξ i * x i := by
      intro x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ξ i * x i = ξ i * x i
      rfl
    simp_rw [hinner]
    have hp_eq : ∫ x, Complex.exp (((∑ i, ξ i * x i : ℝ) : ℂ) * Complex.I) ∂μp =
        ∫ x, (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hhp_int.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm _ Complex.I]
    have hm_eq : ∫ x, Complex.exp (((∑ i, ξ i * x i : ℝ) : ℂ) * Complex.I) ∂μm =
        ∫ x, (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ (hhm_int.aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; ext x
      rw [ENNReal.toReal_ofReal (le_max_right _ _), Complex.real_smul, mul_comm _ Complex.I]
    rw [hp_eq, hm_eq]
    have hp_intC : Integrable (fun x => (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) (gaussMeasure n) := by
      refine hhp_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hhp_int.aestronglyMeasurable).mul
          (by fun_prop : Measurable fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (le_max_right _ _)]
    have hm_intC : Integrable (fun x => (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) (gaussMeasure n) := by
      refine hhm_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hhm_int.aestronglyMeasurable).mul
          (by fun_prop : Measurable fun x : Fin n → ℝ => Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
          Real.norm_of_nonneg (le_max_right _ _)]
    have hsub : (∫ x, (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n) -
        (∫ x, (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) ∂gaussMeasure n) = 0 := by
      rw [← integral_sub hp_intC hm_intC]
      have hpt : (fun x : Fin n → ℝ => (hp x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) -
          (hm x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ))) =
          fun x => (h x : ℂ) * Complex.exp (Complex.I * ((∑ i, ξ i * x i : ℝ) : ℂ)) := by
        ext x
        have hdiff : hp x - hm x = h x := by
          dsimp only [hp, hm]
          rcases le_total 0 (h x) with hx | hx
          · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
        rw [← sub_mul, ← Complex.ofReal_sub, hdiff]
      rw [hpt]
      exact hfourier ξ
    exact sub_eq_zero.mp hsub
  have hν_eq : νp = νm := Measure.ext_of_charFun hchar
  have hμ_eq : μp = μm := by
    have := congrArg (Measure.map e.symm) hν_eq
    simpa [νp, νm, Measure.map_map e.symm.measurable e.measurable] using this
  -- Deduce h =ᵐ 0 from μp = μm using a measurable version h' of h
  let h' : (Fin n → ℝ) → ℝ := hh.aestronglyMeasurable.mk h
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_ae : h =ᵐ[gaussMeasure n] h' := hh.aestronglyMeasurable.ae_eq_mk
  let A : Set (Fin n → ℝ) := {x | 0 < h' x}
  let B : Set (Fin n → ℝ) := {x | h' x < 0}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hh'_meas
  have hB_meas : MeasurableSet B := measurableSet_lt hh'_meas measurable_const
  have hA_zero : ∫⁻ x in A, ENNReal.ofReal (hp x) ∂gaussMeasure n = 0 := by
    have hEq := congrArg (fun μ : Measure (Fin n → ℝ) => μ A) hμ_eq
    rw [withDensity_apply _ hA_meas, withDensity_apply _ hA_meas] at hEq
    rw [hEq]
    refine lintegral_eq_zero_iff' (hhm_int.aemeasurable.ennreal_ofReal.restrict) |>.mpr ?_
    filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_mem hA_meas] with x hxeq hxA
    have hpos : 0 < h x := hxeq ▸ hxA
    simp only [hm, Pi.zero_apply, max_eq_right (by linarith : -h x ≤ 0), ENNReal.ofReal_zero]
  have hB_zero : ∫⁻ x in B, ENNReal.ofReal (hm x) ∂gaussMeasure n = 0 := by
    have hEq := congrArg (fun μ : Measure (Fin n → ℝ) => μ B) hμ_eq
    rw [withDensity_apply _ hB_meas, withDensity_apply _ hB_meas] at hEq
    rw [← hEq]
    refine lintegral_eq_zero_iff' (hhp_int.aemeasurable.ennreal_ofReal.restrict) |>.mpr ?_
    filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_mem hB_meas] with x hxeq hxB
    have hneg : h x < 0 := hxeq ▸ hxB
    simp only [hp, Pi.zero_apply, max_eq_right (by linarith : h x ≤ 0), ENNReal.ofReal_zero]
  have hae_A : ∀ᵐ x ∂gaussMeasure n, x ∈ A → ENNReal.ofReal (hp x) = 0 :=
    (ae_restrict_iff' hA_meas).mp ((lintegral_eq_zero_iff' hhp_int.aemeasurable.ennreal_ofReal.restrict).mp hA_zero)
  have hae_B : ∀ᵐ x ∂gaussMeasure n, x ∈ B → ENNReal.ofReal (hm x) = 0 :=
    (ae_restrict_iff' hB_meas).mp ((lintegral_eq_zero_iff' hhm_int.aemeasurable.ennreal_ofReal.restrict).mp hB_zero)
  filter_upwards [hh'_ae, hae_A, hae_B] with x hxeq hA hB
  simp only [Pi.zero_apply]
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · have hxB : x ∈ B := by dsimp [B]; linarith
    have h0 := ENNReal.ofReal_eq_zero.mp (hB hxB)
    dsimp only [hm] at h0
    linarith [le_max_left (-h x) 0]
  · exact heq
  · have hxA : x ∈ A := by dsimp [A]; linarith
    have h0 := ENNReal.ofReal_eq_zero.mp (hA hxA)
    dsimp only [hp] at h0
    linarith [le_max_left (h x) 0]

end Lemma25Parseval

theorem solution :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ), GrothendieckLB.IsSignFn f →
      Summable (fun m => GrothendieckPD.Digits.coeff m f f) ∧
        ∑' m, GrothendieckPD.Digits.coeff m f f = 1 := by
  intro n f hf
  let E := Lp ℝ 2 (gaussMeasure n)
  let e : (Fin n → ℕ) → E := fun α => (Lemma25Parseval.memLp_psiVec α).toLp (Lemma25Parseval.psiVec α)
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro α β
    rw [L2.inner_def]
    have hcongr : (fun x => ⟪e α x, e β x⟫_ℝ) =ᵐ[gaussMeasure n]
        fun x => Lemma25Parseval.psiVec α x * Lemma25Parseval.psiVec β x := by
      filter_upwards [(Lemma25Parseval.memLp_psiVec α).coeFn_toLp,
        (Lemma25Parseval.memLp_psiVec β).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hcongr, Lemma25Parseval.integral_gaussMeasure_eq_gaussExp,
      Lemma25Parseval.gaussExp_psiVec_mul_psiVec]
  have hbot : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hortho : ∀ α : Fin n → ℕ, ∫ x, h x * Lemma25Parseval.psiVec α x ∂gaussMeasure n = 0 := by
      intro α
      have h0 : ⟪e α, h⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hh (e α) (Submodule.subset_span ⟨α, rfl⟩)
      rw [L2.inner_def] at h0
      have hcongr : (fun x => ⟪e α x, h x⟫_ℝ) =ᵐ[gaussMeasure n]
          fun x => h x * Lemma25Parseval.psiVec α x := by
        filter_upwards [(Lemma25Parseval.memLp_psiVec α).coeFn_toLp] with x h1
        rw [h1]
        simp only [RCLike.inner_apply, conj_trivial]
      rwa [integral_congr_ae hcongr] at h0
    have hae := Lemma25Parseval.ae_zero_of_ortho_psiVec (Lp.memLp h) hortho
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (gaussMeasure n)).symm)
  let b : HilbertBasis (Fin n → ℕ) ℝ E := HilbertBasis.mkOfOrthogonalEqBot he_ortho hbot
  let fL2 : E := (Lemma25Parseval.memLp_signFn hf).toLp f
  have hpars := b.hasSum_inner_mul_inner fL2 fL2
  have hinner_f : ⟪fL2, fL2⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hcongr : (fun x => ⟪fL2 x, fL2 x⟫_ℝ) =ᵐ[gaussMeasure n] fun _ => (1 : ℝ) := by
      filter_upwards [(Lemma25Parseval.memLp_signFn hf).coeFn_toLp] with x h1
      rw [h1]
      simp only [RCLike.inner_apply, conj_trivial]
      rcases hf.2 x with h | h <;> simp [h]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  rw [hinner_f] at hpars
  have hterm : ∀ α : Fin n → ℕ, ⟪fL2, b α⟫_ℝ * ⟪b α, fL2⟫_ℝ = (Lemma25Parseval.hhat f α) ^ 2 := by
    intro α
    have hbα : b α = e α := HilbertBasis.coe_mkOfOrthogonalEqBot he_ortho hbot ▸ rfl
    rw [hbα, real_inner_comm fL2 (e α), ← sq]
    congr 1
    rw [L2.inner_def]
    have hcongr : (fun x => ⟪fL2 x, e α x⟫_ℝ) =ᵐ[gaussMeasure n]
        fun x => f x * Lemma25Parseval.psiVec α x := by
      filter_upwards [(Lemma25Parseval.memLp_signFn hf).coeFn_toLp,
        (Lemma25Parseval.memLp_psiVec α).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hcongr, Lemma25Parseval.integral_gaussMeasure_eq_gaussExp]
    rfl
  have hpars' : HasSum (fun α : Fin n → ℕ => (Lemma25Parseval.hhat f α) ^ 2) 1 := by
    simpa only [hterm] using hpars
  have hgroup : HasSum (fun m : ℕ => GrothendieckPD.Digits.coeff m f f) 1 := by
    have h1 := hpars'.tsum_fiberwise (fun α : Fin n → ℕ => ∑ i, α i)
    refine h1.congr_fun fun m => ?_
    rw [Lemma25Parseval.coeff_eq_sum_hhat]
    let equiv : {α // α ∈ Finset.Nat.antidiagonalTuple n m} ≃ {α : Fin n → ℕ // ∑ i, α i = m} :=
      Equiv.subtypeEquivRight fun α => Finset.Nat.mem_antidiagonalTuple
    have hts : (∑' α : {α : Fin n → ℕ // ∑ i, α i = m}, (Lemma25Parseval.hhat f α.1) ^ 2) =
        ∑' α : {α // α ∈ Finset.Nat.antidiagonalTuple n m}, (Lemma25Parseval.hhat f α.1) ^ 2 := by
      simpa [equiv] using (equiv.tsum_eq (fun α : {α : Fin n → ℕ // ∑ i, α i = m} =>
        (Lemma25Parseval.hhat f α.1) ^ 2)).symm
    change ∑ α ∈ Finset.Nat.antidiagonalTuple n m, Lemma25Parseval.hhat f α * Lemma25Parseval.hhat f α =
      ∑' α : {α : Fin n → ℕ // ∑ i, α i = m}, (Lemma25Parseval.hhat f α.1) ^ 2
    rw [hts, tsum_fintype,
      Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n m) (fun α => (Lemma25Parseval.hhat f α) ^ 2)]
    refine Finset.sum_congr rfl fun α _ => (sq _).symm
  exact ⟨hgroup.summable, hgroup.tsum_eq⟩
