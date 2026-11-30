-- Prove2me | solution 1 for WirtingerFlow.expected_hessian
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:14:48.063935+00:00
-- url     : https://prove2.me/submissions/cc3af807-d225-411d-9539-a10d3df7a0f7

import Mathlib
import Definitions.hex_b4.hex_cd.Def_WirtingerFlow_Basic

open MeasureTheory ProbabilityTheory Complex Matrix

namespace WirtingerFlow

theorem _root_.solution {n : ℕ} (x : Sig n) (hx : ‖x‖ = 1) :
    (∀ m : ℕ, 1 ≤ m → ∀ i j,
      ∫ A, hess (rows A) (meas (rows A) x) x i j ∂(gaussModel m n) = expHess x i j) ∧
    (∀ (ν : Measure ℂ) (M : ℝ), IsAdmissible ν M → ∫ d, ‖d‖ ^ 2 ∂ν = 1 →
      ∀ L : ℕ, 1 ≤ L → ∀ i j,
        ∫ d, hess (cdpVecs d) (meas (cdpVecs d) x) x i j ∂(cdpModel ν L n) = expHess x i j) := by
  have fourth (ν : Measure ℂ) (M : ℝ) (h : IsAdmissible ν M)
      (hn : ∫ d, ‖d‖ ^ 2 ∂ν = 1) : ∫ d, ‖d‖ ^ 4 ∂ν = 2 := by
    simpa [hn] using h.2.2.2.2.2
  classical
  have offDiagonal (i j : Fin n) :
      (∑ k : Fin n, ∑ l : Fin n, ((if i = k ∧ j = l then (1 : ℂ) else 0) +
        (if i = l ∧ j = k then 1 else 0)) * (x k * x l)) = 2 * x i * x j := by
    simp [add_mul, Finset.sum_add_distrib, ite_and, ite_mul]
    ring
  let pick (i t : Fin n) (z : ℂ) := if t = i then z else 1
  let localTerm (i j k l t : Fin n) (z : ℂ) :=
    pick i t z * pick j t z * pick k t (star z) * pick l t (star z)
  have factor (ν : Measure ℂ) [IsProbabilityMeasure ν] (i j k l : Fin n) :
      (∫ a : Fin n → ℂ, a i * a j * star (a k) * star (a l)
        ∂Measure.pi (fun _ => ν)) =
      ∏ t, ∫ z, localTerm i j k l t z ∂ν := by
    rw [← integral_fintype_prod_eq_prod]
    apply integral_congr_ae
    filter_upwards with a
    simp only [localTerm, Finset.prod_mul_distrib]
    simp [pick]
  have tensor (ν : Measure ℂ) [IsProbabilityMeasure ν]
      (m1 : ∫ z, z ∂ν = 0) (mb : ∫ z, (starRingEnd ℂ) z ∂ν = 0)
      (m2 : ∫ z, z * z ∂ν = 0)
      (mp : ∫ z, z * (starRingEnd ℂ) z ∂ν = 1)
      (m4 : ∫ z, z * z * (starRingEnd ℂ) z * (starRingEnd ℂ) z ∂ν = 2)
      (i j k l : Fin n) :
      (∫ a : Fin n → ℂ, a i * a j * star (a k) * star (a l) ∂Measure.pi (fun _ => ν)) =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
    rw [factor]
    let s : Finset (Fin n) := {i,j,k,l}
    have restrict : (∏ t ∈ s, ∫ z, localTerm i j k l t z ∂ν) =
        ∏ t, ∫ z, localTerm i j k l t z ∂ν := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro t _ ht
      simp [s] at ht
      simp [localTerm, pick, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
    rw [← restrict]
    dsimp only [s]
    clear restrict s
    rcases eq_or_ne j i with e | hji
    · subst j
      rcases eq_or_ne k i with e | hki
      · subst k
        rcases eq_or_ne l i with e | hli
        · subst l
          simp [Finset.prod_insert, localTerm, pick, m4] <;> norm_num
        ·
          simp [Finset.prod_insert, localTerm, pick, mb, hli, hli.symm]
      ·
        rcases eq_or_ne l i with e | hli
        · subst l
          simp [Finset.prod_insert, localTerm, pick, mb, hki, hki.symm]
        ·
          rcases eq_or_ne l k with e | hlk
          · subst l
            simp [Finset.prod_insert, localTerm, pick, m2, hki, hki.symm]
          ·
            simp [Finset.prod_insert, localTerm, pick, mb, m2, hki, hki.symm, hli, hli.symm, hlk, hlk.symm]
    ·
      rcases eq_or_ne k i with e | hki
      · subst k
        rcases eq_or_ne l i with e | hli
        · subst l
          simp [Finset.prod_insert, localTerm, pick, m1, hji, hji.symm]
        ·
          rcases eq_or_ne l j with e | hlj
          · subst l
            simp [Finset.prod_insert, localTerm, pick, mp, hji, hji.symm]
          ·
            simp [Finset.prod_insert, localTerm, pick, m1, mb, mp, hji, hji.symm, hli, hli.symm, hlj, hlj.symm]
      ·
        rcases eq_or_ne k j with e | hkj
        · subst k
          rcases eq_or_ne l i with e | hli
          · subst l
            simp [Finset.prod_insert, localTerm, pick, mp, hji, hji.symm]
          ·
            rcases eq_or_ne l j with e | hlj
            · subst l
              simp [Finset.prod_insert, localTerm, pick, m1, hji, hji.symm]
            ·
              simp [Finset.prod_insert, localTerm, pick, m1, mb, mp, hji, hji.symm, hli, hli.symm, hlj, hlj.symm]
        ·
          rcases eq_or_ne l i with e | hli
          · subst l
            simp [Finset.prod_insert, localTerm, pick, m1, mb, mp, hji, hji.symm, hki, hki.symm, hkj, hkj.symm]
          ·
            rcases eq_or_ne l j with e | hlj
            · subst l
              simp [Finset.prod_insert, localTerm, pick, m1, mb, mp, hji, hji.symm, hki, hki.symm, hkj, hkj.symm]
            ·
              rcases eq_or_ne l k with e | hlk
              · subst l
                simp [Finset.prod_insert, localTerm, pick, m1, hji, hji.symm, hki, hki.symm, hkj, hkj.symm]
              ·
                simp [Finset.prod_insert, localTerm, pick, m1, mb, hji, hji.symm, hki, hki.symm, hkj, hkj.symm, hli, hli.symm, hlj, hlj.symm, hlk, hlk.symm]
  have absProduct (z : ℂ) : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.mul_conj z).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq z))
  have absFourth (z : ℂ) : z * z * (starRingEnd ℂ) z * (starRingEnd ℂ) z = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
    calc
      _ = (z * (starRingEnd ℂ) z)^2 := by ring
      _ = _ := by rw [absProduct]; push_cast; ring
  have maskTensor (ν : Measure ℂ) (M : ℝ) (h : IsAdmissible ν M)
      (hn : ∫ d, ‖d‖ ^ 2 ∂ν = 1) (i j k l : Fin n) :
      (∫ a : Fin n → ℂ, a i * a j * star (a k) * star (a l) ∂Measure.pi (fun _ => ν)) =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
    letI := h.1
    apply tensor ν h.2.2.2.1
    · change (∫ z, (starRingEnd ℂ) z ∂ν) = 0
      rw [integral_conj, h.2.2.2.1, map_zero]
    · simpa only [pow_two] using h.2.2.2.2.1
    · simp_rw [absProduct]
      rw [integral_complex_ofReal, hn, Complex.ofReal_one]
    · simp_rw [absFourth]
      rw [integral_complex_ofReal, fourth ν M h hn]
      norm_num
  let ρ := gaussianReal 0 (1/2 : NNReal)
  let E := fun t : ℝ => Real.exp (t^2/4)
  have dE (t : ℝ) : HasDerivAt E (t/2 * E t) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 4).exp using 1 <;> dsimp [E] <;> ring
  have mg : mgf (fun t : ℝ => t) ρ = E := by
    rw [mgf_fun_id_gaussianReal]
    funext t
    dsimp [E]
    congr 1
    norm_num
    ring
  have realFourth : ∫ t : ℝ, t^4 ∂ρ = 3/4 := by
    have hd : deriv E = fun t => t/2 * E t := funext fun t => (dE t).deriv
    have d2 : deriv (fun t : ℝ => t/2 * E t) = fun t => (1/2 + t^2/4) * E t := by
      funext t
      erw [(((hasDerivAt_id t).div_const 2).mul (dE t)).deriv]
      dsimp
      ring
    have d3 : deriv (fun t : ℝ => (1/2 + t^2/4) * E t) =
        fun t => (3*t/4 + t^3/8) * E t := by
      funext t
      erw [(((((hasDerivAt_id t).pow 2).div_const 4).const_add (1/2)).mul (dE t)).deriv]
      dsimp
      ring
    calc
      _ = iteratedDeriv 4 (mgf (fun t : ℝ => t) ρ) 0 := by
        rw [iteratedDeriv_mgf_zero] <;> simp [ρ]
      _ = _ := by
        rw [mg, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          hd, d2, d3]
        erw [((((((hasDerivAt_id (0:ℝ)).const_mul 3).div_const 4).add
          (((hasDerivAt_id 0).pow 3).div_const 8))).mul (dE 0)).deriv]
        norm_num [E]
  let Z := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I
  have mz : Measurable Z := by dsimp [Z]; fun_prop
  letI : IsProbabilityMeasure stdCGauss := Measure.isProbabilityMeasure_map mz.aemeasurable
  have changeLaw (f : ℂ → ℂ) (hf : Continuous f) :
      (∫ z, f z ∂stdCGauss) = ∫ p, f (Z p) ∂ρ.prod ρ :=
    integral_map mz.aemeasurable hf.aestronglyMeasurable
  let mon := fun (a b : ℕ) (p : ℝ × ℝ) => ((p.1^a * p.2^b : ℝ) : ℂ)
  have intPow (a : ℕ) : Integrable (fun t : ℝ => t^a) ρ :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun t : ℝ => t) (by simp [ρ]) a
  have intMon (a b : ℕ) : Integrable (mon a b) (ρ.prod ρ) :=
    ((intPow a).mul_prod (intPow b)).ofReal
  have evalMon (a b : ℕ) : (∫ p, mon a b p ∂ρ.prod ρ) =
      (((∫ t : ℝ, t^a ∂ρ) * (∫ t : ℝ, t^b ∂ρ) : ℝ) : ℂ) := by
    dsimp only [mon]
    rw [integral_complex_ofReal, integral_prod_mul (fun t : ℝ => t^a) (fun t : ℝ => t^b)]
  have r1 : (∫ t : ℝ, t ∂ρ) = 0 := by simp [ρ]
  have r2 : (∫ t : ℝ, t^2 ∂ρ) = 1/2 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := (1/2 : NNReal))
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [ρ] using h
  have g1 : (∫ z : ℂ, z ∂stdCGauss) = 0 := by
    rw [changeLaw (fun z => z) continuous_id]
    change (∫ p, Z p ∂ρ.prod ρ) = 0
    have e (p) : Z p = mon 1 0 p + mon 0 1 p * I := by simp [Z, mon]
    simp_rw [e]
    rw [integral_add (intMon 1 0) ((intMon 0 1).mul_const I), integral_mul_const,
      evalMon, evalMon]
    simp [r1]
  have g2 : (∫ z : ℂ, z * z ∂stdCGauss) = 0 := by
    rw [changeLaw _ (by fun_prop)]
    have e (p) : Z p * Z p = (mon 2 0 p - mon 0 2 p) + mon 1 1 p * (2*I) := by
      simp [Z, mon]; linear_combination (p.2 : ℂ)^2 * Complex.I_sq
    simp_rw [e]
    erw [integral_add ((intMon 2 0).sub (intMon 0 2)) ((intMon 1 1).mul_const _),
      integral_sub (intMon 2 0) (intMon 0 2), integral_mul_const, evalMon, evalMon, evalMon]
    simp [r1]
  have eabs (p) : Z p * (starRingEnd ℂ) (Z p) = mon 2 0 p + mon 0 2 p := by
    simp [Z, mon]; linear_combination -(p.2 : ℂ)^2 * Complex.I_sq
  have gp : (∫ z : ℂ, z * (starRingEnd ℂ) z ∂stdCGauss) = 1 := by
    rw [changeLaw _ (by fun_prop)]
    simp_rw [eabs]
    rw [integral_add (intMon 2 0) (intMon 0 2), evalMon, evalMon]
    norm_num [r2, ρ]
  have g4 : (∫ z : ℂ, z * z * (starRingEnd ℂ) z * (starRingEnd ℂ) z ∂stdCGauss) = 2 := by
    rw [changeLaw _ (by fun_prop)]
    have e (p) : Z p * Z p * (starRingEnd ℂ) (Z p) * (starRingEnd ℂ) (Z p) =
        mon 4 0 p + mon 0 4 p + mon 2 2 p * 2 := by
      calc
        _ = (Z p * (starRingEnd ℂ) (Z p))^2 := by ring
        _ = _ := by rw [eabs]; simp [mon]; ring
    simp_rw [e]
    erw [integral_add ((intMon 4 0).add (intMon 0 4)) ((intMon 2 2).mul_const _),
      integral_add (intMon 4 0) (intMon 0 4), integral_mul_const, evalMon, evalMon, evalMon]
    norm_num [r2, realFourth, ρ]
  let T := fun (u : Fin n → ℂ) (i j k l : Fin n) =>
    u i * u j * (starRingEnd ℂ) (u k) * (starRingEnd ℂ) (u l)
  let K := fun (i j k l : Fin n) =>
    (if i = k ∧ j = l then (1 : ℂ) else 0) + (if i = l ∧ j = k then 1 else 0)
  have diagContract (i j : Fin n) :
      (∑ k : Fin n, ∑ l : Fin n, K i l j k * (x k * (starRingEnd ℂ) (x l))) =
        (if i = j then 1 else 0) + x i * (starRingEnd ℂ) (x j) := by
    have sumNorm : (∑ k, x k * (starRingEnd ℂ) (x k)) = 1 := by
      simp_rw [absProduct]
      rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hx]
      norm_num
    by_cases e : i = j
    · subst j
      simp [K, add_mul, Finset.sum_add_distrib, ite_and, ite_mul, mul_ite, sumNorm]
    · simp [K, e, ite_and, ite_mul, mul_ite]
  let V {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℂ) (v : ℂ) :=
    Integrable f μ ∧ (∫ s, f s ∂μ) = v
  have vsum {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
      {f : J → Ω → ℂ} {v : J → ℂ} (h : ∀ j, V μ (f j) (v j)) :
      V μ (fun s => ∑ j, f j s) (∑ j, v j) := by
    exact ⟨integrable_finsetSum _ (fun j _ => (h j).1),
      (integral_finsetSum _ (fun j _ => (h j).1)).trans (Finset.sum_congr rfl fun j _ => (h j).2)⟩
  have vscale {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {v : ℂ}
      (h : V μ f v) (c : ℂ) : V μ (fun s => f s * c) (v * c) :=
    ⟨h.1.mul_const _, by rw [integral_mul_const, h.2]⟩
  have vconj {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ} {v : ℂ}
      (h : V μ f v) : V μ (fun s => (starRingEnd ℂ) (f s)) ((starRingEnd ℂ) v) := by
    refine ⟨h.1.mono ?_ ?_, by rw [integral_conj, h.2]⟩
    · exact Complex.continuous_conj.comp_aestronglyMeasurable h.1.1
    · filter_upwards with s; simp
  have quartic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → Fin n → ℂ)
      (hu : ∀ i, Measurable (fun s => u s i))
      (hm : ∀ i j k l, (∫ s, T (u s) i j k l ∂μ) = K i j k l) (i j k l : Fin n) :
      V μ (fun s => T (u s) i j k l) (K i j k l) := by
    have hp (a b : Fin n) : Integrable (fun s => T (u s) a b a b) μ := by
      apply Integrable.of_integral_ne_zero
      rw [hm]
      by_cases h : a = b <;> simp [K, h]
    refine ⟨((hp i j).norm.add (hp k l).norm).mono' ?_ ?_, hm ..⟩
    · apply Measurable.aestronglyMeasurable
      dsimp [T]; fun_prop
    · filter_upwards with s
      simp only [Pi.add_apply, T, norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖u s i‖ * ‖u s j‖ - ‖u s k‖ * ‖u s l‖),
        sq_nonneg (‖u s i‖ * ‖u s j‖ + ‖u s k‖ * ‖u s l‖)]
  let ip := fun (u : Fin n → ℂ) => ∑ k, x k * (starRingEnd ℂ) (u k)
  have blocks {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → Fin n → ℂ}
      (ht : ∀ i j k l, V μ (fun s => T (u s) i j k l) (K i j k l)) (i j : Fin n) :
      V μ (fun s => ip (u s) * (starRingEnd ℂ) (ip (u s)) * (u s i * (starRingEnd ℂ) (u s j)))
        ((if i = j then 1 else 0) + x i * (starRingEnd ℂ) (x j)) ∧
      V μ (fun s => ip (u s)^2 * (u s i * u s j)) (2 * x i * x j) := by
    constructor
    · rw [← diagContract]
      convert vsum (fun k => vsum (fun l => vscale (ht i l j k) (x k * (starRingEnd ℂ) (x l)))) using 1
      funext s
      simp only [ip, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum, T]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    · rw [← offDiagonal]
      convert vsum (fun k => vsum (fun l => vscale (ht i j k l) (x k * x l))) using 1
      funext s
      simp only [ip, pow_two, Finset.sum_mul, Finset.mul_sum, T]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
  have assemble {Ω R : Type} [MeasurableSpace Ω] [Fintype R] [Nonempty R]
      {μ : Measure Ω} (a : Ω → R → Sig n)
      (ht : ∀ r i j k l, V μ (fun s => T (a s r).ofLp i j k l) (K i j k l))
      (i j : Fin n ⊕ Fin n) :
      (∫ s, hess (a s) (meas (a s) x) x i j ∂μ) = expHess x i j := by
    have avg {f : R → Ω → ℂ} {v : ℂ} (h : ∀ r, V μ (f r) v) :
        (∫ s, (Fintype.card R : ℂ)⁻¹ * ∑ r, f r s ∂μ) = v := by
      rw [integral_const_mul, (vsum h).2]
      simp [nsmul_eq_mul, ← mul_assoc, Fintype.card_ne_zero]
    have innerEq (s r) : ip (a s r).ofLp = inner ℂ (a s r) x := rfl
    have D (i j : Fin n) (r : R) := (blocks (ht r) i j).1
    have O (i j : Fin n) (r : R) := (blocks (ht r) i j).2
    simp_rw [innerEq, absProduct] at D
    simp_rw [innerEq] at O
    have dbar (i j : Fin n) (r : R) := vconj (D i j r)
    have obar (i j : Fin n) (r : R) := vconj (O i j r)
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_conj,
      apply_ite, map_one, map_zero, map_ofNat] at dbar obar
    simp only [Complex.ofReal_pow] at D dbar
    simp only [inner_conj_symm] at obar
    have twosub (z : ℂ) : 2*z-z=z := by ring
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [hess, meas, expHess, stack, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, twosub, avg (D i j)]
        ring
      | inr j =>
        simp [hess, expHess, stack, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, avg (O i j)]
        ring
    | inr i =>
      cases j with
      | inl j =>
        simp [hess, expHess, stack, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, avg (obar i j)]
        ring
      | inr j =>
        simp [hess, meas, expHess, stack, Matrix.sum_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, twosub, avg (dbar i j)]
        ring
  have rowLaw (ν : Measure ℂ) [IsProbabilityMeasure ν] (m : ℕ)
      (r : Fin m) (i j k l : Fin n) :
      (∫ A, T (A r) i j k l ∂Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin n => ν))) =
      ∫ a, T a i j k l ∂Measure.pi (fun _ : Fin n => ν) := by
    apply integral_comp_eval (μ := fun _ : Fin m => Measure.pi (fun _ : Fin n => ν)) (i := r) (f := fun a : Fin n → ℂ => T a i j k l)
    dsimp [T]; fun_prop
  constructor
  · intro m hm i j
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    apply assemble rows _ i j
    intro r
    apply quartic (gaussModel m n) (fun A => A r)
    · intro t; change Measurable (fun A : Fin m → Fin n → ℂ => A r t); fun_prop
    · intro a b c d
      refine (rowLaw stdCGauss m r a b c d).trans ?_
      apply tensor stdCGauss g1 _ g2 gp g4
      rw [integral_conj, g1, map_zero]
  · intro ν M ha hn L hL i j
    letI := ha.1
    haveI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    haveI : Nonempty (Fin n) := by
      by_contra! he
      have : x = 0 := Subsingleton.elim _ _
      simp [this] at hx
    let w := fun (k t : Fin n) => Complex.exp (2 * Real.pi * I * (k : ℂ) * (t : ℂ) / (n : ℂ))
    have wn (k t) : ‖w k t‖ = 1 := by
      simp [w, Complex.norm_exp, Complex.div_re, Complex.mul_re, Complex.mul_im]
    have wu (k t) : w k t * (starRingEnd ℂ) (w k t) = 1 := by rw [absProduct, wn]; norm_num
    apply assemble cdpVecs _ i j
    intro r
    apply quartic (cdpModel ν L n) (fun A => (cdpVecs A r).ofLp)
    · intro t; change Measurable (fun A : Fin L → Fin n → ℂ => A r.1 t * w r.2 t); fun_prop
    · intro a b c d
      have e (A : Fin L → Fin n → ℂ) :
          T (cdpVecs A r).ofLp a b c d = T (A r.1) a b c d * T (w r.2) a b c d := by
        dsimp [T, cdpVecs, toSig, w]; simp only [map_mul]; ring
      simp_rw [e]
      rw [integral_mul_const]
      unfold cdpModel
      rw [rowLaw ν L r.1, show (∫ s, T s a b c d ∂Measure.pi (fun _ => ν)) = K a b c d
        from maskTensor ν M ha hn a b c d]
      have pair (a b : Fin n) : T (w r.2) a b a b = 1 := by
        calc
          _ = (w r.2 a * (starRingEnd ℂ) (w r.2 a)) *
              (w r.2 b * (starRingEnd ℂ) (w r.2 b)) := by dsimp [T]; ring
          _ = _ := by rw [wu, wu, one_mul]
      have swap (a b : Fin n) : T (w r.2) a b b a = 1 := by
        rw [← pair a b]; dsimp [T]; ring
      by_cases h : a = c ∧ b = d
      · obtain ⟨rfl,rfl⟩ := h; rw [pair, mul_one]
      · by_cases h' : a = d ∧ b = c
        · obtain ⟨rfl,rfl⟩ := h'; rw [swap, mul_one]
        · simp [K, h, h']

end WirtingerFlow
