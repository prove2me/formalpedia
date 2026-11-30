-- Prove2me | solution 1 for GoodViewsNotEnough.separated_partners_after_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:17:02.797125+00:00
-- url     : https://prove2.me/submissions/821710b4-101e-4c95-9193-2788a9445a4a

import Mathlib
import Definitions.hex_ae.hex_66.Def_GoodViewsNotEnough_Basic

open MeasureTheory Complex

namespace GoodViewsNotEnough

private theorem improve (x : Fin 4 → ℝ) : scalarPred scalarPairLaw x =
    (∑ i, x i ^ 2)/8 - (∑ i, x i)^2/32 -
      (x 0 + x 1 - x 2 - x 3)^2/64 := by
  simp only [scalarPred,scalarPairLaw,Fin.sum_univ_four]
  simp only [show scalarScene 0 = 1 by rfl, show scalarScene 1 = 1 by rfl,
    show scalarScene 2 = -1 by rfl, show scalarScene 3 = -1 by rfl]
  ring

private theorem perturbAux (π' : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : |scalarObjective π' x - scalarObjective scalarPairLaw x| ≤
    (∑ i, ∑ j, |π' i j - scalarPairLaw i j|) / 2 * (∑ k, x k ^ 2) := by
  classical
  let ε := ∑ i, ∑ j, |π' i j - scalarPairLaw i j|
  have pair (i j : Fin 4) : (x i-x j)^2 ≤ 2*∑ k, x k^2 := by
    by_cases hij : i = j
    · subst j
      simp
      positivity
    · have hsub : ({i,j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => x k^2) hsub
        (fun k _ _ => sq_nonneg (x k))
      simp [hij] at hh
      nlinarith [sq_nonneg (x i+x j)]
  let d := fun i j => (π' i j - scalarPairLaw i j) * (x i-x j)^2
  have formula : scalarObjective π' x - scalarObjective scalarPairLaw x =
      1/4 * ∑ i, ∑ j, d i j := by
    simp only [scalarObjective, scalarPred, d, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [formula, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ))]
  have absSum : |∑ i, ∑ j, d i j| ≤ ∑ i, ∑ j, |d i j| :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs ..)
  have major : ∑ i, ∑ j, |d i j| ≤ ε * (2*∑ k, x k^2) := by
    simp only [ε, Finset.sum_mul, d, abs_mul, show ∀ z : ℝ, |z^2| = z^2 by intro z; exact abs_of_nonneg (sq_nonneg z)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pair i j) (abs_nonneg _)
  linarith [absSum.trans major]

private theorem chooseSwap (y : Fin 4 → ℝ) (hlarge : 1/1600 < max
    (signOrbitDist y (y ∘ ⇑(Equiv.swap (0:Fin 4) 1))^2)
    (signOrbitDist y (y ∘ ⇑(Equiv.swap (2:Fin 4) 3))^2)) : ∃ T ∈ sceneSwaps, 1/40 < signOrbitDist y (y ∘ ⇑T) := by
  have pos (T : Equiv.Perm (Fin 4)) : 0 ≤ signOrbitDist y (y ∘ ⇑T) :=
    le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have step (T : Equiv.Perm (Fin 4)) (h : 1/1600 < signOrbitDist y (y ∘ ⇑T)^2) :
      1/40 < signOrbitDist y (y ∘ ⇑T) := by
    by_contra! hn
    have := mul_self_le_mul_self (pos T) hn
    linarith only [this,h]
  rcases lt_max_iff.mp hlarge with h|h
  · exact ⟨Equiv.swap 0 1, Or.inl rfl, step (Equiv.swap 0 1) h⟩
  · exact ⟨Equiv.swap 2 3, Or.inr rfl, step (Equiv.swap 2 3) h⟩

private theorem finiteG : IsFiniteMeasure gridFreq := by
  constructor
  simp only [gridFreq, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

private theorem point (a b : ℂ) (g v : ℝ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hg : 0 ≤ g)
    (hd : ‖a-b‖ ≤ v/2) :
    1024*(‖b-(g:ℂ)‖^2-‖a-(g:ℂ)‖^2) - (‖b‖^2-‖a‖^2) ≤
    (1023 + 1024*g)*v := by
  have h1 : ‖b‖ - ‖a‖ ≤ v/2 := by
    linarith only [hd, (abs_le.mp (abs_norm_sub_norm_le a b)).1]
  have hv : 0 ≤ v/2 := (norm_nonneg _).trans hd
  have h2 := mul_le_mul h1 (show ‖b‖+‖a‖ ≤ 2 by linarith) (by positivity) hv
  have h3 := (Complex.abs_re_le_norm (a-b)).trans hd
  rw [Complex.sub_re] at h3
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 hg
  have id (z : ℂ) : ‖z-(g:ℂ)‖^2 = ‖z‖^2 - 2*g*z.re+g^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [id,id]
  nlinarith only [h2,h4]

private theorem prob (x : Fin 4 → ℝ) : IsProbabilityMeasure (scalarLaw x) := by
  constructor
  norm_num [scalarLaw,Measure.finsetSum_apply,Measure.smul_apply, Fin.sum_univ_succ]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
  norm_num [ENNReal.toReal_add]

private theorem wpos (j : Fin 17) : 0 ≤ scalarWeight j := by
  unfold scalarWeight gaussCF
  split_ifs <;> positivity

private theorem ie_nz (t x : ℝ) : ‖Complex.exp (t * x * I)‖ = 1 := by
  have : (t : ℂ) * x * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private theorem ie_int {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : (Fin N → ℝ) → ℂ)
    (hF : Continuous F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    Integrable F (Measure.pi fun _ : Fin N => μ) :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

private theorem ie_E1 {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ → ℂ) (n : Fin N) :
    ∫ y, z (y n) ∂(Measure.pi fun _ : Fin N => μ) = ∫ x, z x ∂μ := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
    (fun i (x : ℝ) => if i = n then z x else 1)
  have hl : ∀ y : Fin N → ℝ, ∏ i, (if i = n then z (y i) else 1) = z (y n) := fun y => by
    rw [Fintype.prod_eq_single n (fun i hi => by simp [hi])]; simp
  have hr : ∏ i, ∫ x, (if i = n then z x else (1:ℂ)) ∂μ = ∫ x, z x ∂μ := by
    rw [Fintype.prod_eq_single n (fun i hi => by simp [hi])]; simp
  simp only [hl, hr] at h; exact h

private theorem ie_E2 {N : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (z w : ℝ → ℂ) (n m : Fin N)
    (hnm : n ≠ m) :
    ∫ y, z (y n) * w (y m) ∂(Measure.pi fun _ : Fin N => μ) = (∫ x, z x ∂μ) * ∫ x, w x ∂μ := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
    (fun i (x : ℝ) => if i = n then z x else if i = m then w x else 1)
  have hl : ∀ y : Fin N → ℝ, ∏ i, (if i = n then z (y i) else if i = m then w (y i) else 1)
      = z (y n) * w (y m) := fun y => by
    rw [Fintype.prod_eq_mul n m hnm (fun i hi => by simp [hi.1, hi.2])]; simp [hnm.symm]
  have hr : ∏ i, ∫ x, (if i = n then z x else if i = m then w x else (1:ℂ)) ∂μ
      = (∫ x, z x ∂μ) * ∫ x, w x ∂μ := by
    rw [Fintype.prod_eq_mul n m hnm (fun i hi => by simp [hi.1, hi.2])]; simp [hnm.symm]
  simp only [hl, hr] at h; exact h

private theorem ie_sum (N : ℕ) (c : ℂ) :
    ∑ n : Fin N, ∑ m : Fin N, (if n = m then (1:ℂ) else c) = N * (N * c + (1 - c)) := by
  have : ∀ n m : Fin N, (if n = m then (1:ℂ) else c) = c + if n = m then 1 - c else 0 := by
    intro n m; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
  ring

private theorem enc (imag : Bool) (n : ℕ) (v lo hi : ℚ)
    (h : |v|/(n+1) ≤ 1/2 ∧ lo ≤
      (∑ m ∈ Finset.range n, v^m * (if imag then (if m%4=0 then 1 else if m%4=2 then -1 else 0) else 1) / m.factorial) - |v|^n/n.factorial*2 ∧
      (∑ m ∈ Finset.range n, v^m * (if imag then (if m%4=0 then 1 else if m%4=2 then -1 else 0) else 1) / m.factorial) + |v|^n/n.factorial*2 ≤ hi) :
    (lo:ℝ) ≤ (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ∧
    (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ≤ (hi:ℝ) := by
  let coeff (m : ℕ) : ℚ := if m % 4 = 0 then 1 else if m % 4 = 2 then -1 else 0
  let poly (imag : Bool) (n : ℕ) (v : ℚ) : ℚ := ∑ m ∈ Finset.range n,
    v^m * (if imag then coeff m else 1) / m.factorial
  let err (n : ℕ) (v : ℚ) := |v|^n / n.factorial * 2
  have approx (imag : Bool) (n : ℕ) (v : ℚ) (hv : |v|/(n+1) ≤ 1/2) :
      |(if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) - (poly imag n v : ℝ)| ≤
        (err n v : ℝ) := by
    let w : ℂ := if imag then (v:ℂ)*I else (v:ℂ)
    have hn : ‖w‖ = |(v:ℝ)| := by
      have h : ‖(v:ℂ)‖ = |(v:ℝ)| := Complex.norm_real _
      cases imag <;> simp [w,norm_mul,h]
    have hh := Complex.exp_bound' (x := w) (n := n) (by
      rw [hn]
      have h := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at h ⊢
      exact h)
    have hh' := (Complex.abs_re_le_norm _).trans hh
    rw [Complex.sub_re,Complex.re_sum,hn] at hh'
    have ic (m : ℕ) : (I^m).re = (coeff m : ℝ) := by
      rw [Complex.I_pow_eq_pow_mod]
      have h : m%4 < 4 := Nat.mod_lt _ (by decide)
      unfold coeff
      interval_cases k : m%4 <;> norm_num [Complex.I_sq,Complex.I_pow_three]
    have id (m : ℕ) : (w^m / (m.factorial:ℂ)).re =
        ((v^m * (if imag then coeff m else 1) / m.factorial : ℚ) : ℝ) := by
      cases imag <;> simp [w,mul_pow,← Complex.ofReal_ratCast,← Complex.ofReal_pow,
        Complex.mul_re,ic] <;> push_cast <;> ring
    simp_rw [id] at hh'
    have ew : (Complex.exp w).re = if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ) := by
      cases imag <;> simp [w,← Complex.ofReal_ratCast,← Complex.ofReal_exp]
    rw [ew] at hh'
    unfold err poly
    push_cast
    push_cast at hh'
    exact hh'
  have enclosure (imag : Bool) (n : ℕ) (v lo hi : ℚ)
      (h : |v|/(n+1) ≤ 1/2 ∧ lo ≤ poly imag n v - err n v ∧ poly imag n v + err n v ≤ hi) :
      (lo:ℝ) ≤ (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ∧
      (if imag then Real.cos (v:ℝ) else Real.exp (v:ℝ)) ≤ (hi:ℝ) := by
    have he := abs_le.mp (approx imag n v h.1)
    have hl := (Rat.cast_le (K := ℝ)).mpr h.2.1
    have hu := (Rat.cast_le (K := ℝ)).mpr h.2.2
    push_cast at hl hu
    constructor <;> linarith only [he.1,he.2,hl,hu]
  exact enclosure imag n v lo hi h

private theorem cmpCF (t : ℝ) : charFun (scalarLaw scalarComparator) t =
    (((Real.cos (t/10)+Real.cos (13*t/10))/2 : ℝ) : ℂ) := by
  rw [charFun_apply_real,scalarLaw,integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac]
    norm_num [scalarComparator, Fin.sum_univ_succ,Complex.real_smul]
    push_cast
    simp only [Complex.cos]
    ring_nf
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private theorem pairBound (t b c : ℝ) :
    ‖Complex.exp (t*b*I) + Complex.exp (t*c*I) -
      2 * Complex.exp (((b+c)*t/2 : ℝ)*I)‖ ≤ (((b-c)*t/2)^2) := by
  let m := (b+c)*t/2
  let d := (b-c)*t/2
  have eq : (Complex.exp (t*b*I)+Complex.exp (t*c*I))/2 =
      Complex.exp ((m:ℂ)*I)*(Real.cos d : ℝ) := by
    dsimp [m,d]
    rw [Complex.ofReal_cos,Complex.cos]
    push_cast
    rw [mul_div_assoc',mul_add,← Complex.exp_add,← Complex.exp_add]
    congr 2 <;> congr 1 <;> ring
  have h : Complex.exp (t*b*I)+Complex.exp (t*c*I)-2*Complex.exp ((m:ℂ)*I) =
      2*Complex.exp ((m:ℂ)*I)*((Real.cos d - 1:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination 2*eq
  rw [h,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  change ‖(2:ℂ)‖ * 1 * -(Real.cos d - 1) ≤ d^2
  norm_num <;> linarith only [Real.one_sub_sq_div_two_le_cos (x := d)]

private theorem normBound (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
    (∑ i, x i^2) ≤ 16*scalarObjective scalarPairLaw x := by
  have ep : 0 ≤ iidEP 1024 gridFreq (scalarLaw x) :=
    integral_nonneg (fun y => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun t => sq_nonneg _)))
  change _ ≤ 16 * (scalarPred scalarPairLaw x + 1/49 * _)
  rw [improve, show ∑ i, x i = 0 from hx, Fin.sum_univ_four]
  have hc : x 0+x 1+x 2+x 3=0 := by simpa only [Fin.sum_univ_four] using (show ∑ i,x i=0 from hx)
  rw [show x 3 = -(x 0+x 1+x 2) by linarith only [hc]]
  linarith only [ep,sq_nonneg (x 0-x 1),sq_nonneg (x 0+x 1+2*x 2)]

private theorem comparatorPred : scalarPred scalarPairLaw scalarComparator = 121 / 400 := by
  rw [improve]
  simp only [Fin.sum_univ_four, show scalarComparator 0 = 1/10 by rfl,
    show scalarComparator 1 = 13/10 by rfl, show scalarComparator 2 = -1/10 by rfl,
    show scalarComparator 3 = -13/10 by rfl]
  norm_num

private theorem permPred (x : Fin 4 → ℝ) (T : Equiv.Perm (Fin 4)) :
    scalarPred scalarPairLaw (x ∘ ⇑T) =
    (∑ i, x i ^ 2)/8 - (∑ i, x i)^2/32 -
    (x (T 0)+x (T 1)-x (T 2)-x (T 3))^2/64 := by
  rw [improve]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp T (fun i => x i ^ 2),Equiv.sum_comp T x]

private theorem jBounds (ν : Measure ℝ) [IsFiniteMeasure ν] (x : Fin 4 → ℝ) :
    0 ≤ selfTerm ν (scalarLaw x) ∧ selfTerm ν (scalarLaw x) ≤ freqMass ν := by
  letI := prob x
  constructor
  · exact integral_nonneg (fun t => sq_nonneg _)
  · calc
      _ ≤ ∫ _, (1:ℝ) ∂ν := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        exact ae_of_all _ fun t => by
          have h := norm_charFun_le_one (μ := scalarLaw x) t
          nlinarith [sq_nonneg (1-‖charFun (scalarLaw x) t‖),
            mul_self_le_mul_self (norm_nonneg _) h]
      _ = _ := by simp [freqMass,Measure.real]

private theorem grid_integral (f : ℝ → ℝ) : (∫ x, f x ∂gridFreq) =
    ∑ j, scalarWeight j * f (scalarNode j) := by
  rw [gridFreq, integral_finsetSum_measure]
  · simp [integral_smul_measure,ENNReal.toReal_ofReal (wpos _),smul_eq_mul]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private theorem ie_cf {N : ℕ} (y : Fin N → ℝ) (t : ℝ) :
    charFun (empiricalLaw y) t = (N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) := by
  rw [charFun_apply_real, empiricalLaw, integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac, Finset.mul_sum]
  · intro n _
    have h0 : Integrable (fun x : ℝ => Complex.exp (t * x * I)) (Measure.dirac (y n)) :=
      Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (t * x * I)).aestronglyMeasurable) 1 (ae_of_all _ fun x => (ie_nz t x).le)
    exact h0.smul_measure (ENNReal.inv_ne_top.2 (by simpa using (Fin.pos n).ne'))

private theorem ie_pert (N : ℕ) (hN : 0 < N) (μ : Measure ℝ) [IsProbabilityMeasure μ] (t g : ℝ) :
    ∫ y, (N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - g‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) =
      N * ‖charFun μ t - g‖ ^ 2 + 1 - ‖charFun μ t‖ ^ 2 := by
  set P := Measure.pi fun _ : Fin N => μ
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℂ, z = fun x : ℝ => Complex.exp (t * x * I) := ⟨_, rfl⟩
  have hzx : ∀ x : ℝ, Complex.exp (t * x * I) = z x := fun x => by rw [hz]
  simp only [hzx]
  have hzn : ∀ x, ‖z x‖ = 1 := fun x => by rw [← hzx]; exact ie_nz t x
  have hzc : Continuous z := by rw [hz]; fun_prop
  have hφ : charFun μ t = ∫ x, z x ∂μ := by rw [charFun_apply_real]; simp only [hzx]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * (starRingEnd ℂ) w := by
    intro w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hpt : ∀ y : Fin N → ℝ,
      (((N : ℝ) * ‖(N : ℂ)⁻¹ * ∑ n, z (y n) - g‖ ^ 2 : ℝ) : ℂ) =
        (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m))
          - g * ∑ n, z (y n) - g * ∑ n, (starRingEnd ℂ) (z (y n)) + N * g ^ 2 := by
    intro y
    push_cast
    rw [key]
    simp only [map_sub, map_mul, map_sum, map_inv₀, map_natCast, Complex.conj_ofReal]
    rw [← Finset.sum_mul_sum]
    field_simp
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hpt)]
  have i1 : ∀ n m : Fin N, Integrable (fun y : Fin N → ℝ =>
      z (y n) * (starRingEnd ℂ) (z (y m))) P := fun n m =>
    ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
  have i2 : ∀ n : Fin N, Integrable (fun y : Fin N → ℝ => z (y n)) P := fun n =>
    ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
  have i3 : ∀ n : Fin N, Integrable (fun y : Fin N → ℝ => (starRingEnd ℂ) (z (y n))) P := fun n =>
    ie_int μ _ (by fun_prop) 1 (fun y => by simp [hzn])
  have ia : Integrable (fun y : Fin N → ℝ =>
      (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m))) P :=
    (integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => i1 n m).const_mul _
  have ib : Integrable (fun y : Fin N → ℝ => (g : ℂ) * ∑ n, z (y n)) P :=
    (integrable_finsetSum _ fun n _ => i2 n).const_mul _
  have ic : Integrable (fun y : Fin N → ℝ => (g : ℂ) * ∑ n, (starRingEnd ℂ) (z (y n))) P :=
    (integrable_finsetSum _ fun n _ => i3 n).const_mul _
  have iab : Integrable (fun y : Fin N → ℝ =>
      (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m)) - g * ∑ n, z (y n)) P := ia.sub ib
  have iabc : Integrable (fun y : Fin N → ℝ =>
      (N : ℂ)⁻¹ * ∑ n, ∑ m, z (y n) * (starRingEnd ℂ) (z (y m)) - g * ∑ n, z (y n)
        - g * ∑ n, (starRingEnd ℂ) (z (y n))) P := iab.sub ic
  rw [integral_add iabc (integrable_const _), integral_sub iab ic, integral_sub ia ib,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => i1 n m),
    integral_finsetSum _ (fun n _ => i2 n), integral_finsetSum _ (fun n _ => i3 n)]
  have e2 : ∀ n m : Fin N, ∫ y, z (y n) * (starRingEnd ℂ) (z (y m)) ∂P =
      if n = m then 1 else (charFun μ t) * (starRingEnd ℂ) (charFun μ t) := by
    intro n m
    split_ifs with h
    · subst h
      have : ∀ y : Fin N → ℝ, z (y n) * (starRingEnd ℂ) (z (y n)) = 1 := by
        intro y; rw [← key, hzn]; simp
      simp [this]
    · rw [ie_E2 μ z (fun x => (starRingEnd ℂ) (z x)) n m h, integral_conj, hφ]
  have e2' : ∀ n : Fin N, ∫ a, ∑ m, z (a n) * (starRingEnd ℂ) (z (a m)) ∂P =
      ∑ m, (if n = m then 1 else (charFun μ t) * (starRingEnd ℂ) (charFun μ t)) := fun n => by
    rw [integral_finsetSum _ (fun m _ => i1 n m)]; exact Finset.sum_congr rfl fun m _ => e2 n m
  simp only [e2']
  rw [ie_sum]
  have e1 : ∀ i : Fin N, ∫ a, z (a i) ∂P = charFun μ t := fun i => by rw [hφ]; exact ie_E1 μ z i
  simp only [integral_conj, e1]
  simp only [ie_E1 μ z, ie_E1 μ (fun x => (starRingEnd ℂ) (z x)), integral_conj, ← hφ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
    probReal_univ, one_smul]
  push_cast
  rw [key, key]
  simp only [map_sub, Complex.conj_ofReal]
  field_simp
  ring

private theorem relative (π' : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
    |scalarObjective π' x - scalarObjective scalarPairLaw x| ≤
      8*(∑ i, ∑ j, |π' i j - scalarPairLaw i j|)*scalarObjective scalarPairLaw x := by
  let F := scalarObjective scalarPairLaw
  let ε := ∑ i, ∑ j, |π' i j - scalarPairLaw i j|
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hp := normBound x hx
  change _ ≤ 8*ε*F x
  apply (perturbAux π' x).trans
  change ε/2 * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hp he]

private theorem invariant (y : Fin 4 → ℝ) (T : Equiv.Perm (Fin 4)) (hT : T ∈ sceneSwaps) :
    scalarObjective scalarPairLaw (y ∘ ⇑T) = scalarObjective scalarPairLaw y := by
  classical
  have law : scalarLaw (y ∘ ⇑T) = scalarLaw y :=
    Equiv.sum_comp T (fun i => (4 : ENNReal)⁻¹ • Measure.dirac (y i))
  rw [scalarObjective, scalarObjective, law, permPred, improve]
  rcases (show T = Equiv.swap 0 1 ∨ T = Equiv.swap 2 3 from hT) with rfl|rfl <;>
    simp (config := {decide := true}) [Equiv.swap_apply_def] <;> ring

private theorem orbit (δ : ℝ) (hd : 0 ≤ δ) (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain)
    (comp : ∀ T : Equiv.Perm (Fin 4), scalarPred scalarPairLaw x -
      scalarPred scalarPairLaw (x ∘ ⇑T) ≤ δ) :
    2 * scalarNuisance x - 24 * δ ≤
      max (signOrbitDist x (x ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ^ 2)
        (signOrbitDist x (x ∘ ⇑(Equiv.swap (2 : Fin 4) 3)) ^ 2) := by
  let a := (x 0-x 1)/2
  let c := (x 2-x 3)/2
  let b := (x 0+x 1)/2
  have hc : x 0+x 1+x 2+x 3 = 0 := by simpa only [Fin.sum_univ_four] using (show ∑ i,x i=0 from hx)
  have e0 : x 0 = b+a := by dsimp [a,b]; ring
  have e1 : x 1 = b-a := by dsimp [a,b]; ring
  have e2 : x 2 = -b+c := by dsimp [b,c]; linarith only [hc]
  have e3 : x 3 = -b-c := by dsimp [b,c]; linarith only [hc]
  have hpair (T : Equiv.Perm (Fin 4)) :
      (x (T 0)+x (T 1)-x (T 2)-x (T 3))^2 - (x 0+x 1-x 2-x 3)^2 ≤ 64*δ := by
    have h := comp T
    rw [permPred,improve] at h
    linarith only [h]
  have h1 := hpair (Equiv.swap 1 2)
  have h2 := hpair (Equiv.swap 1 3)
  change (x 0+x 2-x 1-x 3)^2 - _ ≤ _ at h1
  change (x 0+x 3-x 2-x 1)^2 - _ ≤ _ at h2
  rw [e0,e1,e2,e3] at h1 h2
  have hh : a^2+c^2 ≤ 4*b^2+16*δ := by linarith only [h1,h2]
  have ps (z : Fin 4 → ℝ) : pNorm z ^ 2 = 1/4 * ∑ i, z i^2 :=
    Real.sq_sqrt (by positivity)
  have ss (z : Fin 4 → ℝ) : signOrbitDist x z ^ 2 =
      min ((1/4:ℝ)*∑ i, ((x-z) i)^2) ((1/4:ℝ)*∑ i, ((x+z) i)^2) := by
    rw [← ps,← ps,signOrbitDist]
    rcases le_total (pNorm (x-z)) (pNorm (x+z)) with h|h
    · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (show 0 ≤ pNorm _ from Real.sqrt_nonneg _) h 2)]
    · rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ (show 0 ≤ pNorm _ from Real.sqrt_nonneg _) h 2)]
  rw [ss,ss]
  simp only [scalarNuisance,Fin.sum_univ_four, Pi.sub_apply,Pi.add_apply,Function.comp_apply]
  change 2*(1/4*((x 0-(x 0+x 1)/2)^2+(x 1-(x 0+x 1)/2)^2+
    (x 2-(x 2+x 3)/2)^2+(x 3-(x 2+x 3)/2)^2))-24*δ ≤
      max (min (1/4*((x 0-x 1)^2+(x 1-x 0)^2+(x 2-x 2)^2+(x 3-x 3)^2))
        (1/4*((x 0+x 1)^2+(x 1+x 0)^2+(x 2+x 2)^2+(x 3+x 3)^2)))
      (min (1/4*((x 0-x 0)^2+(x 1-x 1)^2+(x 2-x 3)^2+(x 3-x 2)^2))
        (1/4*((x 0+x 0)^2+(x 1+x 1)^2+(x 2+x 3)^2+(x 3+x 2)^2)))
  rw [e0,e1,e2,e3]
  by_cases h : c^2 ≤ a^2
  · apply le_trans _ (le_max_left _ _)
    apply le_min <;> linarith only [h,hh,hd,sq_nonneg c]
  · apply le_trans _ (le_max_right _ _)
    apply le_min <;> linarith only [lt_of_not_ge h,hh,hd,sq_nonneg a]

private theorem numeric : (1024 * discrepancy gridFreq (scalarLaw scalarComparator) + freqMass gridFreq -
    selfTerm gridFreq (scalarLaw scalarComparator) < 49*(184273/500000 - 121/400)) ∧
    ∑ i, scalarWeight i * (1023 + 1024*gaussCF (scalarNode i))*(scalarNode i)^2 ≤ 347909/100 := by
  let f (t : ℝ) : ℝ := (Real.cos (t/10)+Real.cos (13*t/10))/2
  let e : ℝ := 1/10000000000
  let val (t : ℝ) : ℝ := 1024*(f t-gaussCF t)^2+1-(f t)^2
  have step (t w g c s : ℝ) (hsp : 0 ≤ s) (hw : 0 ≤ w) (hg : |gaussCF t-g| ≤ e)
      (hc : |f t-c| ≤ e) (ha : 0 ≤ g+e) (hk : w ≤ s*(g+e)) :
      w*val t ≤ s*(g+e)*(1024*(|c-g|+2*e)^2+1-c^2+2*|c| *e) := by
    have hd : |f t-gaussCF t| ≤ |c-g|+2*e := by
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp hg).1,(abs_le.mp hg).2,(abs_le.mp hc).1,
        (abs_le.mp hc).2,le_abs_self (c-g),neg_abs_le (c-g)]
    have hs := mul_self_le_mul_self (abs_nonneg _) hd
    rw [← sq,sq_abs,← sq] at hs
    have he := mul_le_mul_of_nonneg_left hc (abs_nonneg c)
    rw [← abs_mul] at he
    have hv : val t ≤ 1024*(|c-g|+2*e)^2+1-c^2+2*|c| *e := by
      unfold val
      nlinarith only [hs,neg_abs_le (c*(f t-c)),he,sq_nonneg (f t-c)]
    have hf : |f t| ≤ 1 := by
      unfold f
      exact abs_le.mpr ⟨by linarith [Real.neg_one_le_cos (t/10), Real.neg_one_le_cos (13*t/10)],
        by linarith [Real.cos_le_one (t/10), Real.cos_le_one (13*t/10)]⟩
    have hn : 0 ≤ val t := by
      have h := mul_self_le_mul_self (abs_nonneg _) hf
      rw [← sq,sq_abs] at h
      unfold val
      nlinarith only [h,sq_nonneg (f t-gaussCF t)]
    exact mul_le_mul hk hv hn (by positivity)
  let qt (i : Fin 17) : ℚ := 5*((i.val:ℚ)-8)/8
  let s (i : Fin 17) : ℚ := if i.val = 0 ∨ i.val = 16 then 5/16 else 5/8
  let v0 (i : Fin 17) := -(qt i)^2/2
  let v1 (i : Fin 17) := qt i/10
  let v2 (i : Fin 17) := 13*qt i/10
  let ε : ℚ := 1/10000000000
  let ix (i : Fin 17) : Fin 9 := ⟨Nat.dist i.val 8, by have := i.isLt; dsimp [Nat.dist]; omega⟩
  let n0 (i : Fin 17) : ℕ := ![1,11,16,21,27,34,41,49,58] (ix i)
  let c0 (i : Fin 17) : ℚ := (![1000000000000,822577562399,457833361772,172421623894,43936933623,7575677444,883826307,69769577,3726653] (ix i) : ℚ)/1000000000000
  let l0 (i : Fin 17) := c0 i - 1/1000000000000
  let r0 (i : Fin 17) := c0 i + 1/1000000000000
  let n1 (i : Fin 17) : ℕ := ![1,9,10,11,12,12,13,13,14] (ix i)
  let c1 (i : Fin 17) : ℚ := (![1000000000000,998047510700,992197667229,982473313101,968912421711,951567948048,930507621912,905813683426,877582561890] (ix i) : ℚ)/1000000000000
  let l1 (i : Fin 17) := c1 i - 1/1000000000000
  let r1 (i : Fin 17) := c1 i + 1/1000000000000
  let n2 (i : Fin 17) : ℕ := ![1,16,21,24,28,31,34,36,39] (ix i)
  let c2 (i : Fin 17) : ℚ := (![1000000000000,687685562221,-54177135027,-762199229341,-994129676081,-605098021090,161895330418,827764183728,976587625728] (ix i) : ℚ)/1000000000000
  let l2 (i : Fin 17) := c2 i - 1/1000000000000
  let r2 (i : Fin 17) := c2 i + 1/1000000000000
  let gg := c0
  let cc (i : Fin 17) := (c1 i + c2 i)/2
  let ub (i : Fin 17) : ℚ := (![2,3655832348,2598063322,5345440915,1173659604,1376482653,1685953645,335539661,10251458] (ix i) : ℚ)/10000000000
  let mb (i : Fin 17) : ℚ := (![1,374602028,666997647,454460535,183297923,47660440,7953700,853904,29786] (ix i) : ℚ)/1000000
  let ok (imag : Bool) (n : ℕ) (v lo hi : ℚ) := |v|/(n+1) ≤ 1/2 ∧ lo ≤
      (∑ m ∈ Finset.range n, v^m * (if imag then (if m%4=0 then 1 else if m%4=2 then -1 else 0) else 1) / m.factorial) - |v|^n/n.factorial*2 ∧
      (∑ m ∈ Finset.range n, v^m * (if imag then (if m%4=0 then 1 else if m%4=2 then -1 else 0) else 1) / m.factorial) + |v|^n/n.factorial*2 ≤ hi
  have tabs : ∀ i, ok false (n0 i) (v0 i) (l0 i) (r0 i) ∧
      ok true (n1 i) (v1 i) (l1 i) (r1 i) ∧ ok true (n2 i) (v2 i) (l2 i) (r2 i) ∧
      gg i - ε ≤ l0 i ∧ r0 i ≤ gg i + ε ∧
      cc i - ε ≤ (l1 i+l2 i)/2 ∧ (r1 i+r2 i)/2 ≤ cc i+ε ∧ 0 ≤ gg i+ε ∧
      s i*(gg i+ε)*(1024*(|cc i-gg i|+2*ε)^2+1-(cc i)^2+2*|cc i| *ε) ≤ ub i ∧
      s i*(gg i+ε)*(1023+1024*(gg i+ε))*(qt i)^2 ≤ mb i := by
    dsimp only [ok,ix,c0,c1,c2,qt,s,v0,v1,v2,ε,n0,l0,r0,n1,l1,r1,n2,l2,r2,gg,cc,ub,mb]
    decide +kernel
  have bounds (i : Fin 17) : scalarWeight i * val (scalarNode i) ≤ (ub i : ℝ) ∧
      scalarWeight i * (1023+1024*gaussCF (scalarNode i))*(scalarNode i)^2 ≤ (mb i : ℝ) := by
    obtain ⟨a,b,c,d₁,d₂,d₃,d₄,d₅,d₆,d₇⟩ := tabs i
    have hg := enc false _ _ _ _ a
    have hx := enc true _ _ _ _ b
    have hy := enc true _ _ _ _ c
    have hn : (qt i : ℝ) = scalarNode i := by simp [qt,scalarNode]
    simp only [Bool.false_eq_true,if_false,if_true,v0,v1,v2,Rat.cast_div,Rat.cast_pow,
      Rat.cast_neg,Rat.cast_ofNat,Rat.cast_mul,hn] at hg hx hy
    have D₁ := (Rat.cast_le (K := ℝ)).mpr d₁
    have D₂ := (Rat.cast_le (K := ℝ)).mpr d₂
    have D₃ := (Rat.cast_le (K := ℝ)).mpr d₃
    have D₄ := (Rat.cast_le (K := ℝ)).mpr d₄
    have D₅ := (Rat.cast_le (K := ℝ)).mpr d₅
    have D₆ := (Rat.cast_le (K := ℝ)).mpr d₆
    have D₇ := (Rat.cast_le (K := ℝ)).mpr d₇
    have he : (ε:ℝ) = e := by norm_num [ε,e]
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_abs,
      Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one,hn,he] at D₁ D₂ D₃ D₄ D₅ D₆ D₇
    have g' : |gaussCF (scalarNode i)-(gg i:ℝ)| ≤ e := by
      unfold gaussCF
      apply abs_le.mpr
      constructor
      · apply le_sub_iff_add_le.mpr
        rw [add_comm, ← sub_eq_add_neg]
        exact D₁.trans hg.1
      · apply sub_le_iff_le_add.mpr
        rw [add_comm]
        exact hg.2.trans D₂
    have c' : |f (scalarNode i)-(cc i:ℝ)| ≤ e := by
      dsimp only [f]
      exact abs_le.mpr ⟨by linarith only [hx.1,hy.1,D₃],by linarith only [hx.2,hy.2,D₄]⟩
    have hs : 0 ≤ (s i : ℝ) := by unfold s; split_ifs <;> norm_num
    have hw : scalarWeight i = (s i : ℝ)*gaussCF (scalarNode i) := by
      unfold scalarWeight s
      split_ifs <;> push_cast <;> ring
    have wk : scalarWeight i ≤ (s i : ℝ)*((gg i:ℝ)+e) := by
      rw [hw]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp g').2]) hs
    constructor
    · exact (step _ _ _ _ _ hs (wpos _) g' c' D₅ wk).trans D₆
    · apply le_trans _ D₇
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul wk (by linarith only [(abs_le.mp g').2]) (by unfold gaussCF; positivity) (mul_nonneg hs D₅)
  constructor
  · have hm : freqMass gridFreq = ∫ _, (1:ℝ) ∂gridFreq := by simp [freqMass,Measure.real]
    rw [discrepancy,selfTerm,hm,grid_integral,grid_integral,grid_integral,
      Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    simp_rw [cmpCF, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    calc
      _ = ∑ i, scalarWeight i * val (scalarNode i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [val,f]
        ring
      _ ≤ ∑ i, (ub i : ℝ) := Finset.sum_le_sum fun i _ => (bounds i).1
      _ < _ := by
        have h : ∑ i, ub i < 49*(184273/500000-121/400) := by dsimp only [ub,ix]; decide +kernel
        simpa only [Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
  · apply (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (bounds i).2).trans
    have h : ∑ i, mb i ≤ 347909/100 := by dsimp only [mb,ix]; decide +kernel
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

private theorem cf (x : Fin 4 → ℝ) (t : ℝ) :
    charFun (scalarLaw x) t = (4:ℂ)⁻¹ * ∑ i, Complex.exp (t * x i * I) := by
  simpa [scalarLaw, empiricalLaw] using ie_cf x t

private theorem grid_ep (x : Fin 4 → ℝ) :
    iidEP 1024 gridFreq (scalarLaw x) = 1024*discrepancy gridFreq (scalarLaw x) +
      freqMass gridFreq - selfTerm gridFreq (scalarLaw x) := by
  letI := prob x
  let μ := scalarLaw x
  letI : IsProbabilityMeasure μ := prob x
  let P := Measure.pi fun _ : Fin 1024 => μ
  let F (t : ℝ) (y : Fin 1024 → ℝ) :=
    (1024:ℝ)*‖(1024:ℂ)⁻¹ * ∑ n, Complex.exp (t * y n * I) - (gaussCF t : ℂ)‖^2
  have hpt (y : Fin 1024 → ℝ) : epStat gridFreq y =
      ∑ i, scalarWeight i * F (scalarNode i) y := by
    unfold epStat discrepancy F
    rw [grid_integral,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ie_cf]
    push_cast
    ring
  have hint (t : ℝ) : Integrable (F t) P := by
    apply Integrable.of_bound (show Continuous (F t) by dsimp [F]; fun_prop).aestronglyMeasurable
      (1024*(1+‖(gaussCF t:ℂ)‖)^2)
    apply ae_of_all
    intro y
    have hb : ‖(1024:ℂ)⁻¹ * ∑ n, Complex.exp (t*y n*I)‖ ≤ 1 := by
      rw [norm_mul,norm_inv]
      have h := norm_sum_le Finset.univ (fun n => Complex.exp (t*y n*I))
      simp only [ie_nz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      norm_num at h ⊢
      linarith only [h]
    have hn := (norm_sub_le ((1024:ℂ)⁻¹ * ∑ n, Complex.exp (t*y n*I)) (gaussCF t : ℂ)).trans
      (add_le_add_left hb _)
    simpa only [F,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1024),norm_pow,norm_norm] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (by norm_num : (0:ℝ) ≤ 1024)
  have z (i : Fin 17) : ∫ y, F (scalarNode i) y ∂P =
      1024*‖charFun μ (scalarNode i) - gaussCF (scalarNode i)‖^2 + 1 -
      ‖charFun μ (scalarNode i)‖^2 := by
    simpa only [Nat.cast_ofNat] using ie_pert 1024 (by decide) μ (scalarNode i) (gaussCF (scalarNode i))
  have mass : freqMass gridFreq = ∫ _, (1:ℝ) ∂gridFreq := by simp [freqMass,Measure.real]
  change (∫ y, epStat gridFreq y ∂P) = _
  simp only [hpt]
  rw [integral_finsetSum Finset.univ (fun i _ => (hint (scalarNode i)).const_mul _)]
  simp_rw [integral_const_mul,z]
  rw [discrepancy,selfTerm,mass,grid_integral,grid_integral,grid_integral,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [μ]
  ring

private theorem projected (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
    1024/2450 < scalarPred scalarPairLaw (sceneCondMean x) +
      1024/49 * discrepancy gridFreq (scalarLaw (sceneCondMean x)) := by
  let b := (x 0+x 1)/2
  let y := sceneCondMean x
  have hc : x 0+x 1+x 2+x 3=0 := by
    change ∑ i, x i = 0 at hx
    simpa only [Fin.sum_univ_four] using hx
  have h0 : y 0 = b := rfl
  have h1 : y 1 = b := rfl
  have h2 : y 2 = -b := by change (x 2+x 3)/2 = -((x 0+x 1)/2); linarith only [hc]
  have h3 : y 3 = -b := h2
  have hp : scalarPred scalarPairLaw y = b^2/4 := by
    rw [improve,Fin.sum_univ_four,Fin.sum_univ_four,h0,h1,h2,h3]
    ring
  have hy (t : ℝ) : charFun (scalarLaw y) t = (Real.cos (t*b) : ℂ) := by
    rw [cf,Fin.sum_univ_four,h0,h1,h2,h3,Complex.ofReal_cos,Complex.cos]
    push_cast
    ring_nf
  let F (i : Fin 17) := scalarWeight i * (Real.cos (scalarNode i*b)-gaussCF (scalarNode i))^2
  have hD : (∑ i ∈ ({4,6,10,12} : Finset (Fin 17)), F i) ≤ discrepancy gridFreq (scalarLaw y) := by
    rw [discrepancy,grid_integral]
    simp_rw [hy, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      mul_nonneg (wpos i) (sq_nonneg _)
  let z := Real.cos ((5/4)*b)
  let g := Real.exp (-(25/32))
  let k := Real.exp (-(25/8))
  have hz : Real.cos ((5/2)*b) = 2*z^2-1 := by
    rw [show (5/2)*b = 2*((5/4)*b) by ring, Real.cos_two_mul]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hD
  norm_num [F,scalarWeight,scalarNode,gaussCF,neg_mul,Real.cos_neg] at hD
  change 5/8*k*(Real.cos ((5/2)*b)-k)^2 + (5/8*g*(z-g)^2 +
    (5/8*g*(z-g)^2 + 5/8*k*(Real.cos ((5/2)*b)-k)^2)) ≤ _ at hD
  rw [hz] at hD
  have hg := enc false 16 (-25/32) (457/1000) (459/1000) (by decide +kernel)
  have hk := enc false 27 (-25/8) (439/10000) (45/1000) (by decide +kernel)
  norm_num at hg hk
  change 457/1000 ≤ g ∧ g ≤ 459/1000 at hg
  change 439/10000 ≤ k ∧ k ≤ 9/200 at hk
  have hg' := mul_le_mul_of_nonneg_right (show 57/100 ≤ 2*(5/8*g) by linarith only [hg.1]) (sq_nonneg (z-g))
  have hk' := mul_le_mul_of_nonneg_right (show 54/1000 ≤ 2*(5/8*k) by linarith only [hk.1]) (sq_nonneg (2*z^2-1-k))
  have ha : (56/100)*(z-458/1000)^2 - 1/10000 ≤ 57/100*(z-g)^2 := by
    linarith only [sq_nonneg ((z-458/1000)-57*(g-458/1000)),
      mul_nonneg (sub_nonneg.mpr hg.1) (sub_nonneg.mpr hg.2)]
  have hb : -2*z^2+1+43/1000-1/4 ≤ (2*z^2-1-k)^2 := by
    linarith only [sq_nonneg (2*z^2-1-k+1/2),hk.1]
  have hc' : 1-((5/4)*b)^2/2 ≤ z := Real.one_sub_sq_div_two_le_cos
  change _ < scalarPred scalarPairLaw y + _
  rw [hp]
  linarith only [hc',hD,ha,hb,hg',hk',sq_nonneg (z-211309/361600)]

private theorem cfDiff (x : Fin 4 → ℝ) (t : ℝ) :
    ‖charFun (scalarLaw x) t - charFun (scalarLaw (sceneCondMean x)) t‖ ≤
    t^2 * scalarNuisance x / 2 := by
  let E (b : ℝ) := Complex.exp (t*b*I)
  let A (b c : ℝ) := E b + E c - 2*E ((b+c)/2)
  have h (b c : ℝ) : ‖A b c‖ ≤ ((b-c)*t/2)^2 := by
    dsimp [A,E]
    have hm : (t:ℂ) * (((b+c)/2 : ℝ):ℂ) * I = ((((b+c)*t/2 : ℝ):ℂ)*I) := by
      push_cast
      ring
    rw [hm]
    exact pairBound t b c
  have eq : charFun (scalarLaw x) t - charFun (scalarLaw (sceneCondMean x)) t =
      (4:ℂ)⁻¹*(A (x 0) (x 1)+A (x 2) (x 3)) := by
    rw [cf,cf]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (4:ℂ)⁻¹*(E (x 0)+E (x 1)+E (x 2)+E (x 3)) -
      4⁻¹*(E ((x 0+x 1)/2)+E ((x 0+x 1)/2)+E ((x 2+x 3)/2)+E ((x 2+x 3)/2)) = _
    dsimp only [A]
    ring
  rw [eq,norm_mul,norm_inv]
  rw [scalarNuisance,Fin.sum_univ_four]
  change ‖(4:ℂ)‖⁻¹*‖A (x 0) (x 1)+A (x 2) (x 3)‖ ≤
    t^2*(1/4*((x 0-(x 0+x 1)/2)^2+(x 1-(x 0+x 1)/2)^2+
      (x 2-(x 2+x 3)/2)^2+(x 3-(x 2+x 3)/2)^2))/2
  norm_num only [Complex.norm_ofNat]
  linarith only [norm_add_le (A (x 0) (x 1)) (A (x 2) (x 3)),h (x 0) (x 1),h (x 2) (x 3)]

private theorem projection :
  scalarObjective scalarPairLaw scalarComparator < 184273 / 500000 ∧
  (∀ x ∈ centeredDomain,
    1024 / 2450 < scalarObjective scalarPairLaw (sceneCondMean x) ∧
    scalarObjective scalarPairLaw (sceneCondMean x) ≤
      scalarObjective scalarPairLaw x + 345459 / 4900 * scalarNuisance x) := by
  classical
  have predDiff (x : Fin 4 → ℝ) : scalarPred scalarPairLaw x -
      scalarPred scalarPairLaw (sceneCondMean x) = scalarNuisance x / 2 := by
    let y := sceneCondMean x
    let a := (x 0 + x 1)/2
    let b := (x 2 + x 3)/2
    change scalarPred _ x - scalarPred _ y = scalarNuisance x / 2
    rw [improve,improve,scalarNuisance]
    simp only [Fin.sum_univ_four, show y 0 = a by rfl, show y 1 = a by rfl,
      show y 2 = b by rfl, show y 3 = b by rfl, ← show y = sceneCondMean x by rfl]
    dsimp only [a,b]
    ring
  letI := finiteG
  have formula (x : Fin 4 → ℝ) : scalarObjective scalarPairLaw x =
      scalarPred scalarPairLaw x + (1024 * discrepancy gridFreq (scalarLaw x) +
      freqMass gridFreq - selfTerm gridFreq (scalarLaw x))/49 := by
    rw [scalarObjective, grid_ep x]
    ring
  constructor
  · rw [formula, comparatorPred]
    linarith only [numeric.1]
  · intro x hx
    constructor
    · let y := sceneCondMean x
      change _ < scalarObjective _ y
      rw [formula]
      linarith only [projected x hx, (jBounds gridFreq y).2]
    · let y := sceneCondMean x
      let u := scalarNuisance x
      have hu : 0 ≤ u := by dsimp [u,scalarNuisance]; positivity
      let A (t : ℝ) := charFun (scalarLaw x) t
      let B (t : ℝ) := charFun (scalarLaw y) t
      have localBound (i : Fin 17) :
          scalarWeight i * (1024*(‖B (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2-
          ‖A (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2) -
          (‖B (scalarNode i)‖^2-‖A (scalarNode i)‖^2)) ≤
          (scalarWeight i*(1023+1024*gaussCF (scalarNode i))*(scalarNode i)^2)*u := by
        letI := prob x
        letI := prob y
        have hh := point (A (scalarNode i)) (B (scalarNode i)) (gaussCF (scalarNode i))
          ((scalarNode i)^2*u) (norm_charFun_le_one _) (norm_charFun_le_one _) (Real.exp_pos _).le (cfDiff x _)
        exact (mul_le_mul_of_nonneg_left hh (wpos i)).trans_eq (by ring)
      have hm := Finset.sum_le_sum (fun (i : Fin 17) (_ : i ∈ Finset.univ) => localBound i)
      rw [← Finset.sum_mul] at hm
      replace hm := hm.trans (mul_le_mul_of_nonneg_right numeric.2 hu)
      change scalarObjective _ y ≤ _
      rw [formula,formula]
      simp only [discrepancy,selfTerm,grid_integral]
      have hdis (i : Fin 17) :
          scalarWeight i * (1024*(‖B (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2-
          ‖A (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2) -
          (‖B (scalarNode i)‖^2-‖A (scalarNode i)‖^2)) =
          (1024*(scalarWeight i * ‖B (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2)
           -1024*(scalarWeight i * ‖A (scalarNode i)-(gaussCF (scalarNode i):ℂ)‖^2)) -
          (scalarWeight i * ‖B (scalarNode i)‖^2-scalarWeight i*‖A (scalarNode i)‖^2) := by ring
      simp only [hdis,Finset.sum_sub_distrib,←Finset.mul_sum,A,B] at hm
      linarith only [hm,predDiff x]

theorem _root_.solution (π' : Fin 4 → Fin 4 → ℝ) (hπ' : IsUniformPairLaw π')
    (hε : ∑ i, ∑ j, |π' i j - scalarPairLaw i j| ≤ 1 / 200000) :
    ∀ y ∈ centeredDomain, IsMinOn (scalarObjective π') centeredDomain y →
      ∃ T ∈ sceneSwaps, 1 / 40 < signOrbitDist y (y ∘ ⇑T) ∧
        0 ≤ scalarObjective π' (y ∘ ⇑T) - scalarObjective π' y ∧
        scalarObjective π' (y ∘ ⇑T) - scalarObjective π' y < 3 / 100000 ∧
        scalarObjective π' (y ∘ ⇑T) - scalarObjective π' y ≤
          16 * (∑ i, ∑ j, |π' i j - scalarPairLaw i j|) *
            ((1 + 8 * ∑ i, ∑ j, |π' i j - scalarPairLaw i j|) /
              (1 - 8 * ∑ i, ∑ j, |π' i j - scalarPairLaw i j|)) * (184273 / 500000) := by
  classical
  let ε := ∑ i, ∑ j, |π' i j - scalarPairLaw i j|
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hu : ε ≤ 1/200000 := hε
  have hd : 0 < 1-8*ε := by linarith
  have ht : (1+8*ε)/(1-8*ε) ≤ 25001/24999 := by
    apply (div_le_iff₀ hd).2
    linarith
  have hbound : 16*ε*((1+8*ε)/(1-8*ε))*(184273/500000) < 3/100000 := by
    have := mul_le_mul hu ht (by positivity : 0 ≤ (1+8*ε)/(1-8*ε)) (by norm_num)
    linarith
  intro y hy hm
  have stable (T : Equiv.Perm (Fin 4)) : y ∘ ⇑T ∈ centeredDomain := by
    change ∑ i, y (T i) = 0
    rw [Equiv.sum_comp]
    exact hy
  have nonneg (T : Equiv.Perm (Fin 4)) :
      0 ≤ scalarObjective π' (y ∘ ⇑T) - scalarObjective π' y :=
    sub_nonneg.mpr (hm (stable T))
  let F := scalarObjective scalarPairLaw
  let H : ℝ := 184273/500000
  let τ := (1+8*ε)/(1-8*ε)
  have cmp : scalarComparator ∈ centeredDomain := by
    change (∑ i, scalarComparator i) = 0
    rw [Fin.sum_univ_four]
    change (1/10 : ℝ) + 13/10 + (-1/10) + (-13/10) = 0
    norm_num
  have rel (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
      |scalarObjective π' x - F x| ≤ 8*ε*F x := relative π' x hx
  have comparison (x : Fin 4 → ℝ) (hx : x ∈ centeredDomain) :
      (1-8*ε)*F y ≤ (1+8*ε)*F x := by
    linarith only [(abs_le.mp (rel y hy)).1,(abs_le.mp (rel x hx)).2,
      (show scalarObjective π' y ≤ scalarObjective π' x from hm hx)]
  have base := projection
  have hcomp : F scalarComparator ≤ H := base.1.le
  have henergy : F y ≤ τ*H := by
    have h := (comparison _ cmp).trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
    dsimp only [τ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [h]
  have hsmall : 16*ε*F y ≤ 16*ε*τ*H := by
    linarith only [mul_le_mul_of_nonneg_left henergy (show 0 ≤ 16*ε by positivity)]
  have raw (T : Equiv.Perm (Fin 4)) :
      |scalarObjective π' (y ∘ ⇑T) - F (y ∘ ⇑T)| ≤ 8*ε*F y := by
    have h := perturbAux π' (y ∘ ⇑T)
    simp only [Function.comp_apply, Equiv.sum_comp T (fun k => y k^2)] at h
    change _ ≤ ε/2 * _ at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left (normBound y hy) he])
  have comp (T : Equiv.Perm (Fin 4)) :
      scalarPred scalarPairLaw y - scalarPred scalarPairLaw (y ∘ ⇑T) ≤ 3/100000 := by
    have h : F y - F (y ∘ ⇑T) ≤ 3/100000 := by
      linarith only [(abs_le.mp (raw T)).2,(abs_le.mp (rel y hy)).1,nonneg T,hsmall.trans_lt hbound]
    have law : scalarLaw (y ∘ ⇑T) = scalarLaw y :=
      Equiv.sum_comp T (fun i => (4 : ENNReal)⁻¹ • Measure.dirac (y i))
    simpa only [F,scalarObjective,law,add_sub_add_right_eq_sub] using h
  obtain ⟨hl,hu'⟩ := base.2 y hy
  have hor := orbit (3/100000) (by norm_num) y hy comp
  have hlarge : 1/1600 < max (signOrbitDist y (y ∘ ⇑(Equiv.swap (0:Fin 4) 1))^2)
      (signOrbitDist y (y ∘ ⇑(Equiv.swap (2:Fin 4) 3))^2) := by
    change _ ≤ F y + _ at hu'
    have hn : F y ≤ (25001/24999)*H := henergy.trans (mul_le_mul_of_nonneg_right ht (by norm_num [H]))
    dsimp only [H] at hn
    linarith only [hl,hu',hor,hn]
  obtain ⟨T,hT,hdist⟩ := chooseSwap y hlarge
  have inv : F (y ∘ ⇑T) = F y := invariant y T hT
  have hz := (abs_le.mp (rel _ (stable T))).2
  rw [inv] at hz
  have excess : scalarObjective π' (y ∘ ⇑T) - scalarObjective π' y ≤ 16*ε*τ*H := by
    linarith only [hz,(abs_le.mp (rel y hy)).1,hsmall]
  exact ⟨T,hT,hdist,nonneg T,excess.trans_lt hbound,excess⟩

end GoodViewsNotEnough
