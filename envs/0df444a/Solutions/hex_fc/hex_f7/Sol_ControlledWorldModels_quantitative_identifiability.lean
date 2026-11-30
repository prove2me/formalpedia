-- Prove2me | solution 1 for ControlledWorldModels.quantitative_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:35:58.314993+00:00
-- url     : https://prove2.me/submissions/8dac0107-263a-4226-ac8d-ec801268d63b

import Mathlib
import Definitions.hex_d2.hex_4c.Def_ControlledWorldModels_Basic

open MeasureTheory ProbabilityTheory

namespace ControlledWorldModels

open Classical in
private theorem mixedMoment {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (f g : Ω → Fin k → ℝ) (hf : ∀ i, MemLp (fun z => f z i) 2 P)
    (hg : ∀ j, MemLp (fun z => g z j) 2 P)
    (H K C : Matrix (Fin k) (Fin k) ℝ)
    (hc : ∀ i j, (∫ z, f z i * g z j ∂P) = C i j) (i j : Fin k) :
    (∫ z, H.mulVec (f z) i * K.mulVec (g z) j ∂P) = ((H*C)*K.transpose) i j := by
  have mix (l : Fin k) : (∫ z, H.mulVec (f z) i * g z l ∂P) = (H*C) i l := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun a z => H i a * (f z a * g z l)) _ fun a _ =>
      ((hf a).integrable_mul (hg l)).const_mul _]
    simp only [integral_const_mul, hc, Matrix.mul_apply]
  have lH : MemLp (fun z => H.mulVec (f z) i) 2 P := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum _ fun a _ => (hf a).const_mul _
  have ex (z : Ω) : H.mulVec (f z) i * K.mulVec (g z) j =
      ∑ a, K j a * (H.mulVec (f z) i * g z a) := by
    conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
    simp only [Finset.mul_sum, mul_left_comm]
  simp_rw [ex]
  rw [integral_finsetSum (f := fun a z => K j a * (H.mulVec (f z) i * g z a)) _ fun a _ =>
    (lH.integrable_mul (hg a)).const_mul _]
  simp only [integral_const_mul, mix]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

open Classical in
private theorem scalarMoment (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let hermiteHe (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
    let hermiteNormalized (k : ℕ) (x : ℝ) := hermiteHe k x / Real.sqrt (k.factorial : ℝ)
    let μ₀ := gaussianReal 0 1
    let F₀ (r : ℝ) (a b : ℕ) (p : ℝ × ℝ) := hermiteNormalized a
      (r * p.1 + Real.sqrt (1-r^2) * p.2) * hermiteNormalized b p.1
    ∀ a b, ∫ p, F₀ ρ a b p ∂μ₀.prod μ₀ = if a=b then ρ^a else 0 := by
  classical
  clear * - hρ0 hρ1
  intro hermiteHe hermiteNormalized μ₀ F₀
  let μ := gaussianReal 0 1
  let s := Real.sqrt (1-ρ^2)
  let F := F₀ ρ
  change ∀ a b, ∫ p, F a b p ∂μ.prod μ = _
  have polyInt (P : Polynomial ℝ) : Integrable (fun x => P.eval x) μ := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [Polynomial.eval_add, Pi.add_def] using hP.add hQ
    | monomial n a =>
      have hp := integrable_pow_of_mem_interior_integrableExpSet
        (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) n
      simpa [Polynomial.eval_monomial] using hp.const_mul a
  have weighted (f : ℝ → ℝ) (hf : Integrable f μ) :
      Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
    rw [show μ = volume.withDensity (gaussianPDF 0 1) from
      gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
    simpa [Pi.smul_apply, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
  have pdfD (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    have dq : HasDerivAt (fun t : ℝ => -t^2/2) (-x) x := by
      exact (((hasDerivAt_id x).pow 2).neg.div_const 2).congr_deriv (by simp [id]; ring)
    have de := dq.exp.const_mul (Real.sqrt (2*Real.pi))⁻¹
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact de.congr_deriv (by ring)
  have stein (f f' : ℝ → ℝ) (d : ∀ x, HasDerivAt f (f' x) x)
      (hf : Integrable f μ) (hf' : Integrable f' μ)
      (hxf : Integrable (fun x => x * f x) μ) :
      ∫ x, x * f x ∂μ = ∫ x, f' x ∂μ := by
    have w := (weighted _ hxf).neg
    have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := gaussianPDFReal 0 1) (v := f) (u' := fun x => -x * gaussianPDFReal 0 1 x)
      (v' := f') (fun x _ => pdfD x) (fun x _ => d x)
      (weighted _ hf') (by convert w using 1; ext x; simp; ring) (weighted _ hf)
    dsimp only [μ]
    rw [integral_gaussianReal_eq_integral_smul (f := fun x => x * f x) one_ne_zero,
      integral_gaussianReal_eq_integral_smul (f := f') one_ne_zero]
    simp only [smul_eq_mul]
    rw [ibp]
    simp only [neg_mul, ← integral_neg, neg_neg]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hd (n : ℕ) : (Polynomial.hermite (n+1)).derivative =
      Polynomial.C (n+1 : ℤ) * Polynomial.hermite n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Polynomial.hermite_succ (n+1), Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_X, ih,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.hermite_succ n]
      push_cast
      simp only [map_add, map_one]
      ring
  have contract (k : ℕ) (z : ℝ) : (∫ x, hermiteHe k (ρ*z+s*x) ∂μ) = ρ^k * hermiteHe k z := by
    let y := fun x : ℝ => ρ * z + s*x
    have hs : s^2 = 1-ρ^2 := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff₀ hρ0.le).mpr hρ1))
    have hInt (n : ℕ) : Integrable (fun x => hermiteHe n (y x)) μ := by
      convert polyInt (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
          (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X)) using 1
      congr 1
      funext x
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    have hxInt (n : ℕ) : Integrable (fun x => x * hermiteHe n (y x)) μ := by
      convert polyInt (Polynomial.X * (((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
          (Polynomial.C (ρ*z) + Polynomial.C s * Polynomial.X))) using 1
      congr 1
      funext x
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_map_algebraMap]
    have recH (n : ℕ) (x : ℝ) : hermiteHe (n+2) x =
        x * hermiteHe (n+1) x - (n+1 : ℝ) * hermiteHe n x := by
      unfold hermiteHe
      rw [Polynomial.hermite_succ (n+1), hd]
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_natCast, map_one]
    change (∫ x, hermiteHe k (y x) ∂μ) = _
    induction k using Nat.twoStepInduction with
    | zero => simp [μ, hermiteHe]
    | one =>
      have hi : Integrable (fun x : ℝ => x) μ :=
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      simp only [hermiteHe, Polynomial.hermite_one, Polynomial.aeval_X, pow_one, y]
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
      simp [μ]
      rw [integral_const_mul s (fun a : ℝ => a), integral_id_gaussianReal, mul_zero]
    | more n ih0 ih1 =>
      have d (x : ℝ) : HasDerivAt (fun t => hermiteHe (n+1) (y t))
          ((s*(n+1)) * hermiteHe n (y x)) x := by
        have dy : HasDerivAt y s x := by
          simpa [y] using ((hasDerivAt_id x).const_mul s).const_add (ρ*z)
        convert ((Polynomial.hermite (n+1)).hasDerivAt_aeval (y x)).comp x dy using 1
        all_goals try rfl
        all_goals simp only [hd, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one] <;> ring
      have st := stein _ _ d (hInt _) ((hInt n).const_mul _) (hxInt _)
      rw [integral_const_mul] at st
      have eqn (x : ℝ) : hermiteHe (n+2) (y x) =
          (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)) -
          (n+1 : ℝ)*hermiteHe n (y x) := by rw [recH]; dsimp [y]; ring
      simp_rw [eqn]
      rw [integral_sub (f := fun x => (ρ*z)*hermiteHe (n+1) (y x) + s*(x*hermiteHe (n+1) (y x)))
        (g := fun x => (n+1 : ℝ)*hermiteHe n (y x)) (by exact ((hInt (n+1)).const_mul (ρ*z)).add ((hxInt (n+1)).const_mul s))
        ((hInt n).const_mul _), integral_add ((hInt (n+1)).const_mul (ρ*z)) ((hxInt (n+1)).const_mul s)]
      simp only [integral_const_mul, st, ih0, ih1, recH n z, pow_succ]
      linear_combination (ρ^n * (n+1) * hermiteHe n z) * hs
  let H := hermiteHe
  have ip (P : Polynomial ℤ) : Integrable (fun x : ℝ => Polynomial.aeval x P) μ := by
    simpa only [Polynomial.eval_map_algebraMap] using polyInt (P.map (algebraMap ℤ ℝ))
  have adj (n : ℕ) (P : Polynomial ℤ) :
      ∫ x, H (n+1) x * Polynomial.aeval x P ∂μ =
      ∫ x, H n x * Polynomial.aeval x P.derivative ∂μ := by
    let A := Polynomial.hermite n
    let U := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P
    let V := fun x : ℝ => Polynomial.aeval x A.derivative * Polynomial.aeval x P
    let W := fun x : ℝ => Polynomial.aeval x A * Polynomial.aeval x P.derivative
    have iU : Integrable U μ := by simpa only [U, map_mul] using ip (A*P)
    have iV : Integrable V μ := by simpa only [V, map_mul] using ip (A.derivative*P)
    have iW : Integrable W μ := by simpa only [W, map_mul] using ip (A*P.derivative)
    have ixU : Integrable (fun x => x*U x) μ := by
      convert ip (Polynomial.X*(A*P)) using 1
      funext x
      rw [map_mul, map_mul, Polynomial.aeval_X]
    have st := stein U (fun x => V x + W x)
      (fun x => (A.hasDerivAt_aeval x).mul (P.hasDerivAt_aeval x)) iU (iV.add iW) ixU
    have he (x : ℝ) : H (n+1) x * Polynomial.aeval x P = x * U x - V x := by
      simp only [H, hermiteHe, Polynomial.hermite_succ n, map_mul, map_sub, Polynomial.aeval_X, U, V, A]
      ring
    simp_rw [he]
    rw [integral_sub ixU iV, st, integral_add iV iW, add_sub_cancel_left]
  have zeroH (n : ℕ) : ∫ x, H (n+1) x ∂μ = 0 := by
    simpa [H, hermiteHe] using adj n 1
  have orth (a b : ℕ) : ∫ x, H a x * H b x ∂μ = if a=b then (a.factorial : ℝ) else 0 := by
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => simp [H, hermiteHe, μ]
      | succ b => simpa only [H, hermiteHe, Polynomial.hermite_zero, map_one, one_mul,
          Nat.zero_ne_add_one, if_false] using zeroH b
    | succ a ih =>
      cases b with
      | zero => simpa [H, hermiteHe] using zeroH a
      | succ b =>
        have eq := adj a (Polynomial.hermite (b+1))
        rw [hd] at eq
        change (∫ x, H (a+1) x * H (b+1) x ∂μ) = _ at eq
        rw [eq]
        have fac (x : ℝ) : H a x * Polynomial.aeval x (Polynomial.C (b+1 : ℤ)*Polynomial.hermite b) =
            (b+1 : ℝ)*(H a x * H b x) := by
          simp only [H, hermiteHe, map_mul, Polynomial.aeval_C, map_add, map_natCast, map_one]
          ring
        simp_rw [fac]
        rw [integral_const_mul, ih]
        by_cases hab : a=b
        · subst b; simp [Nat.factorial_succ]
        · simp [hab]
  intro a b
  let Y (p : ℝ × ℝ) := ρ*p.1+s*p.2
  have mom (n : ℕ) : MemLp Y n (μ.prod μ) := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (n : ENNReal) (by simp)
    exact ((h.comp_fst μ).const_mul ρ).add ((h.comp_snd μ).const_mul s)
  have polyL2 (P : Polynomial ℤ) : MemLp (fun p => Polynomial.aeval (Y p) P) 2 (μ.prod μ) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
    | monomial n c =>
      have hn : MemLp (fun p => Y p ^ n) 2 (μ.prod μ) := by
        apply (memLp_two_iff_integrable_sq (by dsimp [Y]; fun_prop)).mpr
        simpa only [← pow_mul, Real.norm_eq_abs, ← abs_pow, Nat.mul_two,
          pow_add, abs_mul_abs_self] using (mom (n*2)).integrable_norm_pow'
      simpa only [Polynomial.aeval_monomial] using hn.const_mul ((algebraMap ℤ ℝ) c)
  have hB : MemLp (fun x : ℝ => H b x) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((Polynomial.hermite b).continuous_aeval.aestronglyMeasurable)).mpr
    convert ip ((Polynomial.hermite b)^2) using 1
    funext x
    rw [map_pow]
  let G (p : ℝ × ℝ) := H a (Y p) * H b p.1
  have iG : Integrable G (μ.prod μ) :=
    ((hB.comp_fst μ).mul' (polyL2 (Polynomial.hermite a)) : MemLp G 1 _).integrable le_rfl
  have raw : ∫ p, G p ∂μ.prod μ = ρ^a*(if a=b then (a.factorial : ℝ) else 0) := by
    rw [integral_prod G iG]
    change (∫ x, ∫ t, H a (ρ*x+s*t) * H b x ∂μ ∂μ) = _
    simp_rw [integral_mul_const, show ∀ x, (∫ t, H a (ρ*x+s*t) ∂μ) = ρ^a*H a x from contract a]
    simp_rw [mul_assoc, integral_const_mul, orth]
  have ef (p : ℝ × ℝ) : F a b p = G p * ((Real.sqrt a.factorial * Real.sqrt b.factorial)⁻¹) := by
    dsimp [F, F₀, G, H, hermiteNormalized, Y, s]
    ring_nf
  simp_rw [ef]
  rw [integral_mul_const, raw]
  split_ifs with eq
  · subst b
    rw [← sq, Real.sq_sqrt (by positivity)]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · ring

open Classical in
private theorem completeHermiteBasis (d : ℕ) :
    let hermiteHe (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
    let hermiteNormalized (k : ℕ) (x : ℝ) := hermiteHe k x / Real.sqrt (k.factorial : ℝ)
    let multiHermite (α : Fin d → ℕ) (z : Fin d → ℝ) := ∏ j, hermiteNormalized (α j) (z j)
    let γ := stdGauss d
    (∀ α, Continuous (multiHermite α)) →
    (∀ α β, ∫ z, multiHermite α z * multiHermite β z ∂γ = if α=β then 1 else 0) →
    ∃ B : HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 γ), ∀ α, ⇑(B α) =ᵐ[γ] multiHermite α := by
  classical
  clear * - d
  intro hermiteHe hermiteNormalized multiHermite γ hmCont stdOrth
  let μ := gaussianReal 0 1
  letI : IsProbabilityMeasure γ := by dsimp [γ, stdGauss]; infer_instance
  have projExp (L : StrongDual ℝ (Fin d → ℝ)) (t : ℝ) :
      Integrable (fun z => Real.exp (t * L z)) γ := by
    let b := Pi.basisFun ℝ (Fin d)
    have decomp (z : Fin d → ℝ) : t * L z = ∑ i, (t * L (b i)) * z i := by
      have eq := congrArg L (b.sum_repr z)
      simp only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] at eq
      rw [← eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [b]
      ring
    have h := Integrable.fintype_prod (μ := fun _ : Fin d => μ)
      (fun i => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (t * L (b i)))
    apply h.congr
    filter_upwards with z
    rw [decomp z, Real.exp_sum]
  have tiltExp (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
      (hg2 : MemLp g 2 γ) (L : StrongDual ℝ (Fin d → ℝ)) :
      integrableExpSet L (γ.withDensity (fun x => ENNReal.ofReal (g x))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t * L x)) _
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)]
    refine hg2.integrable_mul (show MemLp (fun x => Real.exp (t * L x)) 2 γ from ?_)
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert projExp L (2*t) using 1
    congr 1
    funext x
    rw [pow_two, ← Real.exp_add]
    congr 1 <;> ring
  have momentDetermines (ν κ : Measure (Fin d → ℝ)) [IsFiniteMeasure ν] [IsFiniteMeasure κ]
      (hn : ν = 0 ↔ κ = 0)
      (hν : ∀ L : StrongDual ℝ (Fin d → ℝ), integrableExpSet L ν = Set.univ)
      (hκ : ∀ L : StrongDual ℝ (Fin d → ℝ), integrableExpSet L κ = Set.univ)
      (hm : ∀ (L : StrongDual ℝ (Fin d → ℝ)) (n : ℕ),
        ∫ x, (L x)^n ∂ν = ∫ x, (L x)^n ∂κ) : ν = κ := by
    apply Measure.ext_of_charFunDual
    funext L
    have h1 (t : ℝ) : t ∈ interior (integrableExpSet L ν) := by simp [hν]
    have h2 (t : ℝ) : t ∈ interior (integrableExpSet L κ) := by simp [hκ]
    have a := (hasFPowerSeriesAt_mgf (h1 0)).eventually_hasSum_sub
    have b := (hasFPowerSeriesAt_mgf (h2 0)).eventually_hasSum_sub
    simp only [zero_mul, Real.exp_zero, mul_one, hm] at a
    simp only [zero_mul, Real.exp_zero, mul_one] at b
    have near : mgf L ν =ᶠ[nhds 0] mgf L κ := by
      filter_upwards [a,b] with t ht ht' using ht.unique ht'
    have same := AnalyticOnNhd.eq_of_eventuallyEq
      (𝕜 := ℝ) (fun t _ => analyticAt_mgf (h1 t))
      (fun t _ => analyticAt_mgf (h2 t)) near
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
      ← complexMGF_mul_I L.continuous.measurable.aemeasurable,
      ← complexMGF_mul_I L.continuous.measurable.aemeasurable]
    exact eqOn_complexMGF_of_mgf' same hn (h1 _)
  have projPower (L : StrongDual ℝ (Fin d → ℝ)) (n : ℕ) :
      MemLp (fun x => L x ^ n) 2 γ := by
    have ex : integrableExpSet L γ = Set.univ := Set.eq_univ_of_forall (projExp L)
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simp_rw [← pow_mul]
    exact integrable_pow_of_mem_interior_integrableExpSet (by simp [ex]) _
  have annihilator (u : (Fin d → ℝ) → ℝ) (mu : Measurable u) (u2 : MemLp u 2 γ)
      (orth : ∀ (L : StrongDual ℝ (Fin d → ℝ)) (n : ℕ), ∫ z, u z * L z ^ n ∂γ = 0) :
      ∀ᵐ z ∂γ, u z = 0 := by
    let a := fun x => max (u x) 0
    let b := fun x => max (-u x) 0
    let ν := γ.withDensity (fun x => ENNReal.ofReal (a x))
    let κ := γ.withDensity (fun x => ENNReal.ofReal (b x))
    have a0 (x) : 0 ≤ a x := le_max_right _ _
    have b0 (x) : 0 ≤ b x := le_max_right _ _
    have ma : Measurable a := mu.max measurable_const
    have mb : Measurable b := mu.neg.max measurable_const
    letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
      (u2.pos_part.integrable (by norm_num)).2
    letI : IsFiniteMeasure κ := isFiniteMeasure_withDensity_ofReal
      (u2.neg_part.integrable (by norm_num)).2
    have hm (L : StrongDual ℝ (Fin d → ℝ)) (n : ℕ) :
        ∫ x, L x ^ n ∂ν = ∫ x, L x ^ n ∂κ := by
      have power := projPower L n
      have split (x) : u x * L x ^ n = a x * L x ^ n - b x * L x ^ n := by
        dsimp [a,b]
        rcases le_total 0 (u x) with h|h <;> simp [max_eq_left, max_eq_right, h, neg_nonpos, neg_nonneg] <;> ring
      have e := orth L n
      simp_rw [split] at e
      rw [integral_sub (f := fun x => a x * L x ^ n) (g := fun x => b x * L x ^ n) (u2.pos_part.integrable_mul power) (u2.neg_part.integrable_mul power)] at e
      dsimp only [ν,κ]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simpa only [smul_eq_mul, ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] using sub_eq_zero.mp e
    have mass := hm 0 0
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at mass
    have nz : ν = 0 ↔ κ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp mass ▸ Iff.rfl
    have eq := momentDetermines ν κ nz (tiltExp a ma a0 u2.pos_part)
      (tiltExp b mb b0 u2.neg_part) hm
    have ae := (withDensity_eq_iff_of_sigmaFinite (μ := γ)
      (ma.ennreal_ofReal.aemeasurable) (mb.ennreal_ofReal.aemeasurable)).mp eq
    filter_upwards [ae] with x hx
    have h := congrArg ENNReal.toReal hx
    simp only [ENNReal.toReal_ofReal (a0 _), ENNReal.toReal_ofReal (b0 _)] at h
    change max (u x) 0 = max (-u x) 0 at h
    rcases le_total 0 (u x) with hu | hu
    · rwa [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu)] at h
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)] at h
      linarith only [h]
  let P (i : StrongDual ℝ (Fin d → ℝ) × ℕ) : Lp ℝ 2 γ :=
    (projPower i.1 i.2).toLp _
  have denseP : (Submodule.span ℝ (Set.range P)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    refine Lp.ext (Filter.EventuallyEq.trans (g := (0 : (Fin d → ℝ) → ℝ))
      (annihilator u (Lp.stronglyMeasurable u).measurable (Lp.memLp u) ?_) (Lp.coeFn_zero ℝ 2 γ).symm)
    intro L n
    have e := (Submodule.mem_orthogonal' _ _).mp hu (P (L,n))
      (Submodule.subset_span (Set.mem_range_self _))
    rw [MeasureTheory.L2.inner_def] at e
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [(projPower L n).coeFn_toLp] with x hx
    change u x * L x ^ n = inner ℝ (u x) (((projPower L n).toLp _) x)
    rw [hx, Real.inner_apply, mul_comm]
  classical
  have powerExpansion (n : ℕ) : ∃ (s : Finset ℕ) (c : ℕ → ℝ),
      ∀ x : ℝ, x^n = ∑ k ∈ s, c k * hermiteNormalized k x := by
    let seq : Polynomial.Sequence ℤ := ⟨Polynomial.hermite, Polynomial.degree_hermite⟩
    have units (i : ℕ) : IsUnit (seq i).leadingCoeff := by
      change IsUnit (Polynomial.hermite i).leadingCoeff
      rw [(Polynomial.hermite_monic i).leadingCoeff]
      exact isUnit_one
    let B := seq.basis units
    let d := B.repr (Polynomial.X ^ n)
    refine ⟨d.support, fun k => (d k : ℝ) * Real.sqrt (k.factorial : ℝ), fun x => ?_⟩
    have e := B.linearCombination_repr (Polynomial.X ^ n)
    change ∑ k ∈ d.support, d k • B k = Polynomial.X ^ n at e
    have val := congrArg (Polynomial.aeval x : Polynomial ℤ → ℝ) e
    simp only [map_sum, map_zsmul, map_pow, Polynomial.aeval_X, zsmul_eq_mul] at val
    rw [← val]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, map_intCast]
    change (d k : ℝ) * Polynomial.aeval x (seq.basis units k) = _
    rw [Polynomial.Sequence.basis_eq_self]
    change (d k : ℝ) * hermiteHe k x = _
    dsimp only [hermiteNormalized]
    have hk : 0 < Real.sqrt (k.factorial : ℝ) := by positivity
    field_simp
  let S := Submodule.span ℝ (Set.range multiHermite)
  have monomialSpan (k : Fin d → ℕ) :
      (fun z : Fin d → ℝ => ∏ i, z i ^ k i) ∈ S := by
    choose s c hc using powerExpansion
    have expand : (fun z : Fin d → ℝ => ∏ i, z i ^ k i) =
        ∑ α ∈ Fintype.piFinset (fun i => s (k i)),
          (∏ i, c (k i) (α i)) • multiHermite α := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiHermite,
        ← Finset.prod_mul_distrib]
      rw [← Finset.prod_univ_sum (fun i => s (k i)) (fun i j => c (k i) j * hermiteNormalized j (z i))]
      simp_rw [← hc]
    rw [expand]
    exact S.sum_mem fun α _ => S.smul_mem _ (Submodule.subset_span ⟨α,rfl⟩)
  have projectionSpan (L : StrongDual ℝ (Fin d → ℝ)) (n : ℕ) :
      (fun z => L z ^ n) ∈ S := by
    let b := Pi.basisFun ℝ (Fin d)
    let c := fun i => L (b i)
    have coord (z : Fin d → ℝ) : L z = ∑ i, c i * z i := by
      have e := congrArg L (b.sum_repr z)
      simpa only [map_sum, map_smul, Pi.basisFun_repr, b, c, smul_eq_mul, mul_comm] using e.symm
    let t := Finset.piAntidiag (Finset.univ : Finset (Fin d)) n
    have expand : (fun z => L z ^ n) =
        ∑ k ∈ t, ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, c i ^ k i) •
          (fun z : Fin d → ℝ => ∏ i, z i ^ k i) := by
      funext z
      rw [coord, Finset.sum_pow_eq_sum_piAntidiag]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        mul_assoc, t]
    rw [expand]
    exact S.sum_mem fun k _ => S.smul_mem _ (monomialSpan k)
  have hMem (α : Fin d → ℕ) : MemLp (multiHermite α) 2 γ := by
    apply (memLp_two_iff_integrable_sq (hmCont α).aestronglyMeasurable).mpr
    have e := stdOrth α α
    simp only [if_pos rfl, ← sq] at e
    by_contra h
    rw [integral_undef h] at e
    norm_num at e
  let VV (α : Fin d → ℕ) := (hMem α).toLp _
  have hOrth : Orthonormal ℝ VV := by
    rw [orthonormal_iff_ite]
    intro α β
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (stdOrth α β)
    filter_upwards [(hMem α).coeFn_toLp, (hMem β).coeFn_toLp] with z h1 h2
    change inner ℝ (((hMem α).toLp _) z) (((hMem β).toLp _) z) = _
    rw [h1,h2,Real.inner_apply,mul_comm]
  let K := Submodule.span ℝ (Set.range VV)
  have liftSpan (g) (hg : g ∈ S) : ∃ h : MemLp g 2 γ, h.toLp g ∈ K := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α,rfl⟩ := hx
      exact ⟨hMem α, Submodule.subset_span ⟨α,rfl⟩⟩
    | zero => exact ⟨MemLp.zero, K.zero_mem⟩
    | add x y hx hy ih jh =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := jh
      exact ⟨a.add b, K.add_mem ha hb⟩
    | smul c x hx ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨a.const_smul c, K.smul_mem c ha⟩
  have full : ⊤ ≤ K.topologicalClosure := by
    rw [← denseP]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨L,n⟩,rfl⟩
    exact (liftSpan _ (projectionSpan L n)).choose_spec
  let B := HilbertBasis.mk hOrth full
  have Bcoe (α) : ⇑(B α) =ᵐ[γ] multiHermite α := by
    simpa only [B, HilbertBasis.coe_mk, VV] using (hMem α).coeFn_toLp
  exact ⟨B, Bcoe⟩

open Classical in
private theorem gaussianPairBound {d : ℕ} [NeZero d] (R : Matrix (Fin d) (Fin d) ℝ)
    (sym : R.IsHermitian) (hmin : 0 < lamMin R) (hmax : lamMax R < 1)
    (e : (Fin d → ℝ) → Fin d → ℝ) (he : IsAdmissible e)
    (Q : Measure ((Fin d → ℝ) × (Fin d → ℝ))) [IsGaussian Q]
    (p₁ : MeasurePreserving Prod.fst Q (stdGauss d)) (p₂ : MeasurePreserving Prod.snd Q (stdGauss d))
    (cross : ∀ i j : Fin d, ∫ p, p.1 i * p.2 j ∂Q = R i j)
    (bound : BddAbove ((fun x : Fin d → ℝ => ∑ i, x i * R.mulVec x i) '' {x | sqNorm x = 1}))
    (coord : ∀ i : Fin d, MemLp (fun z : Fin d → ℝ => z i) 2 (stdGauss d))
    (gram : ∀ i j : Fin d, ∫ z, z i * z j ∂stdGauss d = if i=j then 1 else 0)
    (hmoment : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1) :
    ∑ i, ∫ p, e p.1 i * e p.2 i ∂Q ≤ R.trace - (lamMin R-lamMax R^2) * ((d : ℝ) - hermEnergy1 e) := by
  classical
  let V := Fin d → ℝ
  let γ := stdGauss d
  let M := linCoef e
  let q := fun x : V => ∑ i, x i * R.mulVec x i
  let S := q '' {x | sqNorm x = 1}
  let eval (i : Fin d) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
  have mp : MeasurePreserving e γ γ := ⟨he.1, he.2⟩
  have hL2 (i : Fin d) : MemLp (fun z => e z i) 2 γ := (coord i).comp_measurePreserving mp
  let hermiteHe (k : ℕ) (x : ℝ) : ℝ := Polynomial.aeval x (Polynomial.hermite k)
  let hermiteNormalized (k : ℕ) (x : ℝ) := hermiteHe k x / Real.sqrt (k.factorial : ℝ)
  let μ₀ := gaussianReal 0 1
  let F₀ (ρ : ℝ) (a b : ℕ) (p : ℝ × ℝ) := hermiteNormalized a
    (ρ * p.1 + Real.sqrt (1-ρ^2) * p.2) * hermiteNormalized b p.1
  have scalar (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
      ∀ a b, ∫ p, F₀ ρ a b p ∂μ₀.prod μ₀ = if a=b then ρ^a else 0 := by
    exact scalarMoment ρ hρ0 hρ1
  have anisotropic (ρ : Fin d → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
      (α β : Fin d → ℕ) :
      (∫ p, ∏ j, F₀ (ρ j) (α j) (β j) (p j) ∂Measure.pi (fun _ : Fin d => μ₀.prod μ₀)) =
        if α = β then ∏ j, (ρ j)^(α j) else 0 := by
    rw [integral_fintype_prod_eq_prod]
    simp_rw [scalar _ (hρ0 _) (hρ1 _)]
    split_ifs with heq
    · subst β
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp heq
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have higher (ρ : Fin d → ℝ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
      (hρ : ∀ i, 0 ≤ ρ i) (hle : ∀ i, ρ i ≤ r) (α : Fin d → ℕ) (ha : 2 ≤ ∑ i, α i) :
      (∏ i, ρ i ^ α i) ≤ r ^ 2 := by
    calc
      _ ≤ ∏ i, r ^ α i := Finset.prod_le_prod (fun i _ => pow_nonneg (hρ i) _)
        (fun i _ => pow_le_pow_left₀ (hρ i) (hle i) _)
      _ = r ^ (∑ i, α i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_of_le_one hr hr1 ha
  let O : Matrix (Fin d) (Fin d) ℝ := sym.eigenvectorUnitary
  let eig := sym.eigenvalues
  have eigmem (j : Fin d) : eig j ∈ S := by
    refine ⟨⇑(sym.eigenvectorBasis j), ?_, ?_⟩
    · change (∑ k, (sym.eigenvectorBasis j k)^2) = 1
      rw [← EuclideanSpace.real_norm_sq_eq, sym.eigenvectorBasis.orthonormal.1 j, one_pow]
    · simpa [q, dotProduct, eig] using (sym.eigenvalues_eq j).symm
  have eigMin (j : Fin d) : lamMin R ≤ eig j :=
    (csInf_le (show BddBelow S by
      by_contra hf
      exact hmin.ne' (Real.sInf_of_not_bddBelow hf)) (eigmem j))
  have eigLo (j : Fin d) := hmin.trans_le (eigMin j)
  have eigHi (j : Fin d) : eig j ≤ lamMax R := le_csSup bound (eigmem j)
  have diagR : O.transpose * R * O = Matrix.diagonal eig := by
    simpa [O, eig, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      sym.conjStarAlgAut_star_eigenvectorUnitary
  have rotatedCross (i j : Fin d) :
      ∫ p, O.transpose.mulVec p.1 i * O.transpose.mulVec p.2 j ∂Q =
        Matrix.diagonal eig i j := by
    have h := mixedMoment Q Prod.fst Prod.snd
      (fun l => (coord l).comp_measurePreserving p₁) (fun l => (coord l).comp_measurePreserving p₂)
      O.transpose O.transpose R cross i j
    simpa only [Matrix.transpose_transpose, diagR] using h
  have orthLaw : MeasurePreserving O.mulVec γ γ := by
    let out := WithLp.ofLp (p := 2) (V := V)
    have mout : Measurable out := by dsimp [out]; fun_prop
    have hmap := congrArg (Measure.map out)
      (stdGaussian_eq_map_pi_orthonormalBasis sym.eigenvectorBasis)
    rw [← map_pi_eq_stdGaussian, Measure.map_map mout (by fun_prop),
      Measure.map_map mout (by fun_prop)] at hmap
    change γ.map id = γ.map _ at hmap
    rw [Measure.map_id] at hmap
    refine ⟨by fun_prop, ?_⟩
    refine Eq.trans ?_ hmap.symm
    congr 1
    funext z i
    change (∑ j, O i j * z j) = (∑ j, z j • sym.eigenvectorBasis j) i
    simp [O, sym.eigenvectorUnitary_apply, mul_comm]
  have ot_o : O.transpose * O = 1 := by
    simpa [O, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self sym.eigenvectorUnitary
  have invLaw : MeasurePreserving O.transpose.mulVec γ γ := by
    refine ⟨by fun_prop, ?_⟩
    conv_lhs => arg 2; rw [← orthLaw.map_eq]
    rw [Measure.map_map (by fun_prop) orthLaw.measurable]
    have hinv : O.transpose.mulVec ∘ O.mulVec = id := by
      funext z
      simp [Function.comp_apply, Matrix.mulVec_mulVec, ot_o]
    rw [hinv, Measure.map_id]
  let rot := O.transpose.mulVecLin.toContinuousLinearMap
  let x := rot.comp (ContinuousLinearMap.fst ℝ V V)
  let y := rot.comp (ContinuousLinearMap.snd ℝ V V)
  have px : MeasurePreserving x Q γ := invLaw.comp p₁
  have py : MeasurePreserving y Q γ := invLaw.comp p₂
  let X (j : Fin d) := (eval j).comp x
  let Z (j : Fin d) := (eval j).comp y
  let s (j : Fin d) := Real.sqrt (1 - eig j ^ 2)
  have spos (j : Fin d) : 0 < s j := by
    exact Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ (eigLo j).le).mpr ((eigHi j).trans_lt hmax)))
  have ssq (j : Fin d) : s j ^ 2 = 1 - eig j ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp (spos j)).le
  let T (j : Fin d) := (s j)⁻¹ • (Z j - eig j • X j)
  let v := ContinuousLinearMap.pi T
  have cent (g : V × V →L[ℝ] V) (hg : MeasurePreserving g Q γ) (i : Fin d) :
      ∫ p, g p i ∂Q = 0 := by
    have h := integral_map (μ := Q) hg.measurable.aemeasurable (f := fun z : V => z i)
      (measurable_pi_apply i).aestronglyMeasurable
    rw [hg.map_eq] at h
    exact h.symm.trans ((integral_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i)).trans (integral_id_gaussianReal))
  have selfC (g : V × V →L[ℝ] V) (hg : MeasurePreserving g Q γ) (i j : Fin d) :
      ProbabilityTheory.covariance (fun p => g p i) (fun p => g p j) Q = if i=j then 1 else 0 := by
    rw [covariance_eq_sub (show MemLp (fun p => g p i) 2 Q from (coord i).comp_measurePreserving hg) (show MemLp (fun p => g p j) 2 Q from (coord j).comp_measurePreserving hg),
      cent g hg, cent g hg, zero_mul, sub_zero]
    have h := integral_map (μ := Q) hg.measurable.aemeasurable (f := fun z : V => z i * z j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
    rw [hg.map_eq] at h
    exact h.symm.trans (gram i j)
  have cx (i j : Fin d) : covariance (X i) (X j) Q = if i=j then 1 else 0 := selfC x px i j
  have cz (i j : Fin d) : covariance (Z i) (Z j) Q = if i=j then 1 else 0 := selfC y py i j
  have cxz (i j : Fin d) : covariance (X i) (Z j) Q = if i=j then eig i else 0 := by
    rw [covariance_eq_sub (IsGaussian.memLp_dual Q (X i) 2 (by simp)) (IsGaussian.memLp_dual Q (Z j) 2 (by simp))]
    change (∫ p, O.transpose.mulVec p.1 i * O.transpose.mulVec p.2 j ∂Q) -
      (∫ p, x p i ∂Q) * (∫ p, y p j ∂Q) = _
    rw [rotatedCross, cent x px, cent y py, zero_mul, sub_zero, Matrix.diagonal_apply]
  have zL (i : Fin d) : MemLp (Z i) 2 Q := (coord i).comp_measurePreserving py
  have xL (i : Fin d) : MemLp (X i) 2 Q := (coord i).comp_measurePreserving px
  have tFn (j : Fin d) : ⇑(T j) = (s j)⁻¹ • (⇑(Z j) - eig j • ⇑(X j)) := rfl
  have xt (i j : Fin d) : covariance (X i) (T j) Q = 0 := by
    rw [tFn, covariance_smul_right, covariance_sub_right (xL i) (zL j) ((xL j).const_smul (eig j)),
      covariance_smul_right, cxz, cx]
    split_ifs with heq
    · subst j; simp
    · simp
  have tt (i j : Fin d) : covariance (T i) (T j) Q = if i=j then 1 else 0 := by
    have tL : MemLp (T j) 2 Q := ((zL j).sub ((xL j).const_smul (eig j))).const_mul _
    calc
      _ = (s i)⁻¹ * (covariance (Z i) (T j) Q - eig i * covariance (X i) (T j) Q) := by
        conv_lhs => arg 1; rw [tFn]
        rw [covariance_smul_left, covariance_sub_left (zL i) ((xL i).const_smul (eig i)) tL, covariance_smul_left]
      _ = _ := by
        rw [xt, mul_zero, sub_zero, tFn, covariance_smul_right, covariance_sub_right (zL i) (zL j) ((xL j).const_smul (eig j)),
          covariance_smul_right, cz, covariance_comm (Z i) (X j), cxz]
        by_cases h : i=j
        · subst j
          simp only [if_pos rfl, smul_eq_mul, ← sq, ← ssq]
          field_simp [(spos i).ne']
          <;> simp [ssq, sq]
        · simp [h, Ne.symm h]
  have gj : HasGaussianLaw (x.prod v) Q := ⟨isGaussian_map _⟩
  have ind : IndepFun x v Q := gj.indepFun_of_covariance_eval xt
  have gv : HasGaussianLaw v Q := ⟨isGaussian_map _⟩
  have indv : iIndepFun (fun j => ⇑(T j)) Q := gv.iIndepFun_of_covariance_eq_zero
    (fun i j hij => (tt i j).trans (if_neg hij))
  have lawT (j : Fin d) : Q.map (T j) = μ₀ := by
    have gt : HasGaussianLaw (T j) Q := ⟨isGaussian_map _⟩
    rw [gt.map_eq_gaussianReal, ← covariance_self (T j).measurable.aemeasurable, tt]
    have mean : ∫ p, T j p ∂Q = 0 := by
      change (∫ p, (s j)⁻¹ * (y p j - eig j * x p j) ∂Q) = 0
      rw [integral_const_mul, integral_sub (f := fun p => y p j) (g := fun p => eig j * x p j)
        ((zL j).integrable one_le_two) (((xL j).integrable one_le_two).const_mul _),
        integral_const_mul, cent x px, cent y py]
      ring
    change gaussianReal (∫ p, T j p ∂Q) _ = _
    rw [mean]
    simp [μ₀]
  have pv : MeasurePreserving v Q γ := ⟨v.measurable, by
    change Q.map (fun p j => T j p) = _
    rw [indv.map_fun_eq_pi_map (fun j => (T j).measurable.aemeasurable)]
    simp only [lawT]
    rfl⟩
  have pwhite : MeasurePreserving (x.prod v) Q (γ.prod γ) := by
    refine ⟨(x.prod v).measurable, ?_⟩
    exact ((indepFun_iff_map_prod_eq_prod_map_map x.measurable.aemeasurable v.measurable.aemeasurable).mp ind).trans (by rw [px.map_eq, pv.map_eq])
  let multiHermite (α : Fin d → ℕ) (z : Fin d → ℝ) := ∏ j, hermiteNormalized (α j) (z j)
  let μ := μ₀
  letI : IsProbabilityMeasure γ := by dsimp [γ, stdGauss]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ, μ₀]; infer_instance
  have prim (α β : Fin d → ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i ≤ 1) :
      ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        multiHermite α (fun i => a i * p.1 i + Real.sqrt (1 - a i^2) * p.2 i) *
        multiHermite β p.1 ∂γ.prod γ = if α=β then ∏ i, a i ^ α i else 0 := by
    have eq := anisotropic a ha ha' α β
    let f (p : (Fin d → ℝ) × (Fin d → ℝ)) := multiHermite α
      (fun i => a i * p.1 i + Real.sqrt (1 - a i^2) * p.2 i) * multiHermite β p.1
    have mf : Continuous f := by dsimp [f, multiHermite, hermiteNormalized, hermiteHe]; fun_prop
    have mp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _ => μ) (fun _ => μ)
    change ∫ p, f p ∂(Measure.pi (fun _ : Fin d => μ)).prod (Measure.pi (fun _ : Fin d => μ)) = _
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mf.aestronglyMeasurable]
    change (∫ p : Fin d → ℝ × ℝ, (∏ i, hermiteNormalized (α i) (a i * (p i).1 + Real.sqrt (1-a i^2) * (p i).2)) * (∏ i, hermiteNormalized (β i) (p i).1) ∂Measure.pi (fun _ => μ.prod μ)) = _
    simp_rw [← Finset.prod_mul_distrib]
    exact eq
  have pairHerm (α β : Fin d → ℕ) :
      ∫ p, multiHermite α (y p) * multiHermite β (x p) ∂Q =
        if α=β then ∏ i, eig i^α i else 0 := by
    have recn (p : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d) :
        eig i * x p i + (s i) * v p i = y p i := by
      change eig i * x p i + s i * ((s i)⁻¹ * (y p i - eig i * x p i)) = _
      field_simp [(spos i).ne']
      <;> ring
    let f (p : (Fin d → ℝ) × (Fin d → ℝ)) := multiHermite α (fun i => eig i * p.1 i + s i * p.2 i) * multiHermite β p.1
    have mf : Continuous f := by dsimp [f,multiHermite,hermiteNormalized,hermiteHe]; fun_prop
    have pull := integral_map (μ := Q) pwhite.measurable.aemeasurable (f := f) mf.aestronglyMeasurable
    rw [pwhite.map_eq] at pull
    change (∫ p, f p ∂γ.prod γ) = ∫ p, multiHermite α (fun i => eig i * x p i + s i * v p i) * multiHermite β (x p) ∂Q at pull
    simp_rw [recn] at pull
    exact pull.symm.trans (prim α β eig eigLo (fun i => (eigHi i).trans hmax.le))
  have hmCont (α : Fin d → ℕ) : Continuous (multiHermite α) := by
    dsimp [multiHermite,hermiteNormalized,hermiteHe]
    fun_prop
  have stdOrth (α β : Fin d → ℕ) :
      ∫ z, multiHermite α z * multiHermite β z ∂γ = if α = β then 1 else 0 := by
    have e := prim α β (fun _ => 1) (by simp) (by simp)
    simp only [one_pow, sub_self, Real.sqrt_zero, one_mul, zero_mul, add_zero, Finset.prod_const_one] at e
    have me : AEStronglyMeasurable (fun z => multiHermite α z * multiHermite β z) γ :=
      ((hmCont α).mul (hmCont β)).aestronglyMeasurable
    have mp : MeasurePreserving Prod.fst (γ.prod γ) γ := ⟨measurable_fst, by simp⟩
    have pull : ∫ p : (Fin d → ℝ) × (Fin d → ℝ), multiHermite α p.1 * multiHermite β p.1 ∂γ.prod γ =
        ∫ z, multiHermite α z * multiHermite β z ∂γ := by
      rw [← integral_map measurable_fst.aemeasurable (f := fun z => multiHermite α z * multiHermite β z)
        ((hmCont α).mul (hmCont β)).aestronglyMeasurable, mp.map_eq]
    exact pull.symm.trans e
  suffices hBasis : ∃ B : HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 γ),
      ∀ α, ⇑(B α) =ᵐ[γ] multiHermite α by
    obtain ⟨B, Bcoe⟩ := hBasis
    let A := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) x px).toContinuousLinearMap
    let D := (Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) y py).toContinuousLinearMap
    let deg (α : Fin d → ℕ) := ∑ i, α i
    have cross (α β : Fin d → ℕ) :
        inner ℝ (A (B α)) (D (B β)) = if β = α then (∏ i, eig i ^ β i) else 0 := by
      rw [MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (pairHerm β α)
      filter_upwards [Lp.coeFn_compMeasurePreserving (B α) px,
        Lp.coeFn_compMeasurePreserving (B β) py,
        px.quasiMeasurePreserving.ae_eq_comp (Bcoe α),
        py.quasiMeasurePreserving.ae_eq_comp (Bcoe β)] with p h1 h2 h3 h4
      change inner ℝ ((Lp.compMeasurePreserving _ px (B α)) p)
        ((Lp.compMeasurePreserving _ py (B β)) p) = _
      rw [Real.inner_apply,h1,h2,h3,h4]
      exact mul_comm _ _
    let unit (i : Fin d) : Fin d → ℕ := Pi.single i 1
    have degreeOne (α) (h : deg α = 1) : ∃ i, α = unit i := by
      let k : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm α
      have e : k.sum (fun _ n => n) = 1 := by simpa [Finsupp.sum_fintype, k, deg] using h
      obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff k).mp e
      exact ⟨i, by simpa [k, unit, Finsupp.single_eq_pi_single] using congrArg DFunLike.coe hi⟩
    have inj : Function.Injective unit := by
      intro i j h
      by_contra ne
      have e := congrFun h i
      simp [unit, Pi.single_apply, ne, Ne.symm ne] at e
    have hu (i : Fin d) (z : Fin d → ℝ) : multiHermite (unit i) z = z i := by
      dsimp only [multiHermite]
      rw [Finset.prod_eq_single i]
      · simp [unit,hermiteNormalized,hermiteHe]
      · intro j _ hj
        simp [unit, Pi.single_eq_of_ne hj, hermiteNormalized,hermiteHe]
      · simp
    have o_ot : O * O.transpose = 1 := by
      simpa [O, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self sym.eigenvectorUnitary
    have ox (z : Fin d → ℝ) : O.mulVec (O.transpose.mulVec z) = z := by
      simp [Matrix.mulVec_mulVec, o_ot]
    have ox' (z : Fin d → ℝ) : O.transpose.mulVec (O.mulVec z) = z := by
      simp [Matrix.mulVec_mulVec, ot_o]
    let N := M * O
    let a := lamMax R
    let wt (α : Fin d → ℕ) := ∏ i, eig i ^ α i
    have wtU (j : Fin d) : wt (unit j) = eig j := by
      rw [show wt (unit j) = ∏ i, eig i ^ (Pi.single j (1 : ℕ) i) from rfl, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · simp
    have linMoment (i j : Fin d) : ∫ z, e (O.mulVec z) i * z j ∂γ = N i j := by
      have h := integral_map (μ := γ) orthLaw.measurable.aemeasurable
        (f := fun z => e z i * O.transpose.mulVec z j)
        (((measurable_pi_apply i).comp he.1).mul ((measurable_pi_apply j).comp invLaw.measurable)).aestronglyMeasurable
      rw [orthLaw.map_eq] at h
      simp_rw [ox'] at h
      rw [← h]
      have t := mixedMoment γ e id hL2 coord 1 O.transpose M (fun _ _ => rfl) i j
      simpa only [Matrix.one_mulVec, Matrix.one_mul, Matrix.transpose_transpose, id_eq, N] using t
    have row (i : Fin d) : (∫ p, e p.1 i * e p.2 i ∂Q) ≤
        a^2 + ∑ j, (N i j)^2 * (eig j - a^2) := by
      let f := fun z => e (O.mulVec z) i
      have hf2 : MemLp f 2 γ := (hL2 i).comp_measurePreserving orthLaw
      have mf : MeasurePreserving f γ μ₀ := (measurePreserving_eval (fun _ : Fin d => μ₀) i).comp (mp.comp orthLaw)
      let X := hf2.toLp f
      let c (α : Fin d → ℕ) := B.repr X α
      have evalD (α) : inner ℝ (A (B α)) (D X) = c α * wt α := by
        have h := (B.hasSum_repr X).mapL ((innerSL ℝ (A (B α))).comp D)
        have term (β) : ((innerSL ℝ (A (B α))).comp D) (B.repr X β • B β) =
            if β = α then c α * wt α else 0 := by
          simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
            inner_smul_right, cross]
          split_ifs with hβ
          · subst β; rfl
          · ring
        simp_rw [term] at h
        exact h.unique (hasSum_ite_eq α _)
      have variance : inner ℝ X X = ∫ z, f z ^ 2 ∂γ := by
        rw [MeasureTheory.L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) rfl
        filter_upwards [hf2.coeFn_toLp] with z hz
        change inner ℝ ((hf2.toLp f) z) ((hf2.toLp f) z) = _
        rw [Real.inner_apply,hz,sq]
      have energy : HasSum (fun α => c α ^ 2) (∫ z, f z ^ 2 ∂γ) := by
        rw [← variance]
        convert! B.hasSum_inner_mul_inner X X using 1
        funext α
        change (B.repr X α)^2 = _
        rw [B.repr_apply_apply, sq, real_inner_comm X (B α)]
      have corr : HasSum (fun α => c α^2 * wt α)
          (inner ℝ (D X) (A X)) := by
        have h := (B.hasSum_repr X).mapL ((innerSL ℝ (D X)).comp A)
        convert! h using 1
        funext α
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
          innerSL_apply_apply, inner_smul_right]
        rw [real_inner_comm (A (B α)) (D X), evalD]
        change c α ^ 2 * wt α = c α * (c α * wt α)
        ring
      have pairVal : inner ℝ (D X) (A X) = ∫ p, e p.1 i * e p.2 i ∂Q := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_compMeasurePreserving X px, Lp.coeFn_compMeasurePreserving X py,
          px.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp,
          py.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with p h1 h2 h3 h4
        change inner ℝ ((Lp.compMeasurePreserving _ py X) p)
          ((Lp.compMeasurePreserving _ px X) p) = _
        rw [Real.inner_apply,h1,h2,h3,h4]
        change e (O.mulVec (O.transpose.mulVec p.2)) i * e (O.mulVec (O.transpose.mulVec p.1)) i = _
        rw [ox, ox, mul_comm]
      have c0 : c 0 = 0 := by
        change B.repr X 0 = 0
        rw [B.repr_apply_apply, MeasureTheory.L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) (show ∫ z, f z ∂γ = 0 by
          have h := integral_map (μ := γ) mf.measurable.aemeasurable (f := id) measurable_id.aestronglyMeasurable
          rw [mf.map_eq] at h
          simpa [μ₀] using h.symm)
        filter_upwards [Bcoe 0,hf2.coeFn_toLp] with z hz hfz
        change inner ℝ ((B 0) z) ((hf2.toLp f) z) = _
        simp [f,Real.inner_apply,hz,hfz,multiHermite,hermiteNormalized,hermiteHe]

      have coeff (j) : c (unit j) = N i j := by
        change B.repr X (unit j) = _
        rw [B.repr_apply_apply, MeasureTheory.L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) (linMoment i j)
        filter_upwards [Bcoe (unit j),hf2.coeFn_toLp] with z hz hfz
        change inner ℝ ((B (unit j)) z) ((hf2.toLp f) z) = _
        rw [Real.inner_apply,hz,hfz,hu]
        exact mul_comm _ _
      let correction (j : Fin d) := c (unit j)^2 * (eig j - a^2)
      let extra (α : Fin d → ℕ) := ∑ j, if α = unit j then correction j else 0
      have hs : HasSum extra (∑ j, correction j) := hasSum_sum fun j _ => hasSum_ite_eq (unit j) _
      have varOne : (∫ z, f z^2 ∂γ) = 1 := by
        have h := integral_map (μ := γ) mf.measurable.aemeasurable (f := fun t : ℝ => t^2) (by fun_prop)
        rw [mf.map_eq] at h
        exact h.symm.trans hmoment
      rw [varOne] at energy
      rw [pairVal] at corr
      change (∫ p, e p.1 i * e p.2 i ∂Q) ≤ a^2 + ∑ j, (N i j)^2 * (eig j - a^2)
      simp only [← coeff]
      have major := (energy.mul_left (a^2)).add hs
      rw [mul_one] at major
      apply hasSum_le _ corr major
      intro α
      change c α ^ 2 * wt α ≤ a ^ 2 * c α ^ 2 + extra α
      by_cases one : deg α = 1
      · obtain ⟨j,rfl⟩ := degreeOne α one
        simp [extra, inj.eq_iff, correction, wtU]
        <;> ring_nf <;> exact le_rfl
      · have off (j : Fin d) : α ≠ unit j := by
          rintro rfl
          exact one (by simp [deg, unit, Pi.single_apply])
        simp only [extra, if_neg (off _), Finset.sum_const_zero, add_zero]
        by_cases zero : deg α = 0
        · have az : α = 0 := by
            funext j
            exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans zero.le)
          subst α
          simp [c0]
        · have b := higher eig a ((eigLo 0).le.trans (eigHi 0)) hmax.le (fun j => (eigLo j).le) eigHi α (show 2 ≤ deg α by omega)
          exact (mul_le_mul_of_nonneg_left b (sq_nonneg (c α))).trans_eq (mul_comm _ _)
    have mat1 : N * N.transpose = M * M.transpose := by
      simp only [N, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc O, o_ot, Matrix.one_mul]
    have sum1 : (∑ i, ∑ j, N i j^2) = hermEnergy1 e := by
      have h := congrArg Matrix.trace mat1
      simpa [Matrix.trace, Matrix.mul_apply, hermEnergy1, M, sq] using h
    let F (i : Fin d) := ((hL2 i).comp_measurePreserving orthLaw).toLp _
    have innerPair {f g : V → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
        inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, f z * g z ∂γ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
      rw [hz, hz', Real.inner_apply, mul_comm]
    have enOrth : Orthonormal ℝ F := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [show inner ℝ (F i) (F j) = ∫ z, e (O.mulVec z) i * e (O.mulVec z) j ∂γ from innerPair _ _]
      have pp := mp.comp orthLaw
      have h := integral_map (μ := γ) pp.measurable.aemeasurable (f := fun z : V => z i * z j)
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
      rw [pp.map_eq] at h
      exact h.symm.trans (gram i j)
    let col (j : Fin d) := ∑ i, N i j ^ 2
    have bessel (j : Fin d) : col j ≤ 1 := by
      let Z := (coord j).toLp _
      have tz (i : Fin d) : inner ℝ (F i) Z = N i j := (innerPair _ _).trans (linMoment i j)
      have zz : inner ℝ Z Z = 1 := (innerPair _ _).trans (by simpa using gram j j)
      have h := enOrth.sum_inner_products_le (s := Finset.univ) Z
      simpa only [← real_inner_self_eq_norm_sq, zz, tz, Real.norm_eq_abs, sq_abs] using h
    have corr (j : Fin d) : col j * (eig j - a^2) ≤
        eig j - lamMin R + col j * (lamMin R - a^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (eigMin j)) (sub_nonneg.mpr (bessel j))]
    have allt := Finset.sum_le_sum (s := Finset.univ) (fun j _ => corr j)
    have sc : (∑ j, col j) = hermEnergy1 e := (Finset.sum_comm).trans sum1
    have tr : ∑ j, eig j = R.trace := sym.trace_eq_sum_eigenvalues.symm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, tr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sc] at allt
    have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => N i j^2 * (eig j-a^2))] at all
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul] at all
    change _ ≤ (d : ℝ) * a^2 + ∑ j, col j * (eig j-a^2) at all
    change _ ≤ R.trace - (lamMin R - a^2) * _
    linarith only [all, allt]
  exact completeHermiteBasis d hmCont stdOrth

theorem _root_.solution.{u} :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {d m : ℕ} {X : Type u} [MeasurableSpace X] (g : (Fin d → ℝ) ≃ᵐ X)
      (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
      (μ : Measure ((Fin d → ℝ) × (Fin m → ℝ))) (ν : Measure (Fin d → ℝ)),
      IsJointGaussianPolicy μ → IsStationaryTransition A B μ ν →
      ∀ Fc : Set ((Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ), IsRichPredictorClass A B μ ν Fc →
      0 < repMargin A B μ → 0 < transMargin μ →
      ∀ (h : X → Fin d → ℝ) (F : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ),
      Measurable h → IsAdmissible (h ∘ g) → F ∈ Fc → Continuous (Function.uncurry F) →
      encExcess A B μ ν (h ∘ g) ≤ ENNReal.ofReal (c * repMargin A B μ) →
      ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        ∫⁻ z, ENNReal.ofReal (sqNorm (h (g z) - (Q : Matrix (Fin d) (Fin d) ℝ).mulVec z))
            ∂(stdGauss d) ≤
          ENNReal.ofReal C * (encExcess A B μ ν (h ∘ g) / ENNReal.ofReal (repMargin A B μ)) ∧
        ∫⁻ w, ENNReal.ofReal (sqNorm (F (h (g w.1)) w.2 -
            (Q : Matrix (Fin d) (Fin d) ℝ).mulVec (A.mulVec w.1 + B.mulVec w.2))) ∂μ ≤
          ENNReal.ofReal C * predExcess A B μ ν (h ∘ g) F +
            ENNReal.ofReal (C * (1 + opNorm A ^ 2)) *
              (encExcess A B μ ν (h ∘ g) / ENNReal.ofReal (repMargin A B μ)) := by
  suffices align : ∀ {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
      (μ : Measure ((Fin d → ℝ) × (Fin m → ℝ))) (ν : Measure (Fin d → ℝ)),
      IsJointGaussianPolicy μ → IsStationaryTransition A B μ ν →
      ∀ e : (Fin d → ℝ) → Fin d → ℝ, IsAdmissible e → 0 < repMargin A B μ →
      ∀ Δ : ℝ, 0 ≤ Δ →
      condLoss A B μ ν e ≤ ENNReal.ofReal (optValue A B μ) + ENNReal.ofReal Δ →
      ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        ∫⁻ z, ENNReal.ofReal (sqNorm (e z - (Q : Matrix (Fin d) (Fin d) ℝ).mulVec z)) ∂(stdGauss d) ≤
          ENNReal.ofReal (2 * (Δ / repMargin A B μ)) by
    refine ⟨1, 32, by norm_num, by norm_num, ?_⟩
    intro d m X inst g A B μ ν hp ht Fc hFc hm hx h F hh he hF hc hsmall
    have pointwise (u v w : Fin d → ℝ) :
        sqNorm (u + v + w) ≤ 3 * (sqNorm u + sqNorm v + sqNorm w) := by
      unfold sqNorm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (u i - v i), sq_nonneg (u i - w i), sq_nonneg (v i - w i)]
    let D := encExcess A B μ ν (h ∘ g)
    have hfin : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsmall
    have hr : condLoss A B μ ν (h ∘ g) ≤ ENNReal.ofReal (optValue A B μ) + ENNReal.ofReal D.toReal := by
      rw [ENNReal.ofReal_toReal hfin, add_comm]
      exact tsub_le_iff_right.mp (le_refl D)
    obtain ⟨Q, hQ⟩ := align A B μ ν hp ht _ he hm D.toReal ENNReal.toReal_nonneg hr
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos hm, ENNReal.ofReal_toReal hfin] at hQ
    refine ⟨Q, hQ.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num : (2:ℝ) ≤ 32)) _), ?_⟩
    classical
    letI := hp.isGaussian
    letI := ht.isGaussian_noise
    let V := Fin d → ℝ
    let P := μ.prod ν
    let e := h ∘ g
    let obs := fun w : Sample d m => (e w.1.1, w.1.2)
    let S := fun (_ : Unit) => MeasurableSpace.comap obs inferInstance
    have mo : Measurable obs := (he.1.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
    have ms : S () ≤ (inferInstance : MeasurableSpace (Sample d m)) := mo.comap_le
    let q := Q.val
    let z := fun w : Sample d m => w.1.1
    let a := fun w : Sample d m => w.1.2
    let N := (Prod.snd : Sample d m → V)
    let Y := nextState A B
    let R := fun x : V => e x - q.mulVec x
    let Z := fun w : Sample d m => q.mulVec (A.mulVec (z w))
    let B' := fun w : Sample d m => q.mulVec (B.mulVec (a w))
    let T := fun w : Sample d m => q.mulVec (A.mulVec (q.transpose.mulVec (e (z w))))
    let G := fun w : Sample d m => F (e (z w)) (a w)
    let U := condPred A B μ ν e
    let E := fun (v : Sample d m → V) => ∫⁻ w, ENNReal.ofReal (sqNorm (v w)) ∂P
    have sqM : Measurable (fun x : V => ENNReal.ofReal (sqNorm x)) := by unfold sqNorm; fun_prop
    have lin {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) : Measurable M.mulVec :=
      M.mulVecLin.toContinuousLinearMap.measurable
    have lin2 {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Sample d m → Fin l → ℝ)
        (hv : MemLp v 2 P) : MemLp (M.mulVec ∘ v) 2 P := M.mulVecLin.toContinuousLinearMap.comp_memLp' hv
    have lawZ : MeasurePreserving z P (stdGauss d) :=
      (show MeasurePreserving Prod.fst μ _ from ⟨measurable_fst, hp.state_law⟩).comp
        (measurePreserving_fst (μ := μ) (ν := ν))
    have lawY : MeasurePreserving Y P (stdGauss d) := ⟨by unfold Y nextState; fun_prop, ht.stationary⟩
    have lawE : MeasurePreserving e (stdGauss d) (stdGauss d) := ⟨he.1,he.2⟩
    have base2 : MemLp (id : V → V) 2 (stdGauss d) := by
      apply MemLp.of_eval
      intro i
      exact (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
    have hz2 : MemLp z 2 P := base2.comp_measurePreserving lawZ
    have hZ : MemLp Z 2 P := lin2 q _ (lin2 A _ hz2)
    have hR : MemLp (R ∘ Y) 2 P :=
      (base2.comp_measurePreserving (lawE.comp lawY)).sub (lin2 q _ (base2.comp_measurePreserving lawY))
    have hT : MemLp T 2 P := lin2 q _ (lin2 A _ (lin2 q.transpose _ (base2.comp_measurePreserving (lawE.comp lawZ))))
    have hN : MemLp N 2 P := (IsGaussian.memLp_id ν 2 (by simp)).comp_measurePreserving
      (measurePreserving_snd (μ := μ) (ν := ν))
    have hA2 : MemLp a 2 P :=
      ((ContinuousLinearMap.snd ℝ V (Fin m → ℝ)).comp_memLp' (IsGaussian.memLp_id μ 2 (by simp))).comp_measurePreserving
        (measurePreserving_fst (μ := μ) (ν := ν))
    have hB : MemLp B' 2 P := lin2 q _ (lin2 B _ hA2)
    have ob : Measurable[S ()] obs := Measurable.of_comap_le le_rfl
    have actObs := measurable_snd.comp ob
    have encObs := measurable_fst.comp ob
    have mb : Measurable[S ()] B' := (lin q).comp ((lin B).comp actObs)
    have mt : Measurable[S ()] T := (lin q).comp ((lin A).comp ((lin q.transpose).comp encObs))
    have ind : IndepFun obs N P := indepFun_prod (X := fun w : V × (Fin m → ℝ) => (e w.1,w.2))
      (Y := id) ((he.1.comp measurable_fst).prodMk measurable_snd) measurable_id
    have hn := condExp_indep_eq (measurable_snd.comap_le : MeasurableSpace.comap N inferInstance ≤
      (inferInstance : MeasurableSpace (Sample d m))) ms
      ((Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap N inferInstance] N).stronglyMeasurable)
      ind.symm
    have zeroN : ∫ w, N w ∂P = 0 := by
      change (∫ w, (fun x : V => x) w.2 ∂μ.prod ν) = 0
      exact (integral_fun_snd (μ := μ) (ν := ν) (fun x : V => x)).trans (by rw [ht.centered_noise, smul_zero])
    have rotN := q.mulVecLin.toContinuousLinearMap.comp_condExp_comm (m := S ()) (hN.integrable one_le_two)
    have sumY : e ∘ Y = (R ∘ Y + Z + B') + (q.mulVec ∘ N) := by
      funext w
      change e (Y w) = e (Y w) - q.mulVec (A.mulVec (z w) + B.mulVec (a w) + N w) + Z w + B' w + q.mulVec (N w)
      simp only [Matrix.mulVec_add, Z, B']
      abel
    let CR := P[R ∘ Y | S ()]
    let CZ := P[Z | S ()]
    have decompU : U =ᵐ[P] CR + CZ + B' := by
      have h1 := condExp_add (hR.integrable one_le_two) (hZ.integrable one_le_two) (S ())
      have h2 := condExp_add ((hR.add hZ).integrable one_le_two) (hB.integrable one_le_two) (S ())
      have h3 := condExp_add (((hR.add hZ).add hB).integrable one_le_two)
        ((lin2 q _ hN).integrable one_le_two) (S ())
      rw [condExp_of_stronglyMeasurable ms mb.stronglyMeasurable (hB.integrable one_le_two)] at h2
      change P[e ∘ Y | S ()] =ᵐ[P] _
      rw [sumY]
      filter_upwards [h1,h2,h3,hn,rotN] with w t1 t2 t3 t4 t5
      simp only [Pi.add_apply] at t1 t2 t3 ⊢
      change q.mulVec (P[N | S ()] w) = P[q.mulVec ∘ N | S ()] w at t5
      rw [t3,t2,t1,← t5]
      simp [Function.comp_apply, t4, zeroN, CR, CZ]
    let E₂ := fun (x : Sample d m → ℝ) => ∫⁻ w, ENNReal.ofReal (x w ^ 2) ∂P
    have realE (X : Sample d m → ℝ) (h : MemLp X 2 P) :
        E₂ X = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal h.integrable_sq (.of_forall fun x => sq_nonneg _)).symm
    have decomp (X : Sample d m → ℝ) (h : MemLp X 2 P) :
        E₂ (X - P[X | (S ())]) + E₂ (P[X | (S ())]) = E₂ X := by
      have hc := h.condExp (m := (S ())) one_le_two
      rw [realE _ (h.sub hc), realE _ hc, realE _ h,
        ← ENNReal.ofReal_add (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)]
      congr 1
      have hv := integral_condVar_add_variance_condExp ms h
      rw [variance_eq_sub hc, variance_eq_sub h, integral_condExp ms] at hv
      have heq : (∫ x, (condVar (S ()) X P) x ∂P) = ∫ x, ((X - P[X | (S ())]) x)^2 ∂P := by
        unfold condVar
        exact integral_condExp ms
      rw [heq] at hv
      simpa only [Pi.pow_apply] using (show (∫ x, ((X - P[X | (S ())]) x)^2 ∂P) + ∫ x, (P[X | (S ())] ^ 2) x ∂P = ∫ x, (X ^ 2) x ∂P from by linarith only [hv])
    have congrE {X Z : Sample d m → ℝ} (h : X =ᵐ[P] Z) : E₂ X = E₂ Z := by
      apply lintegral_congr_ae
      filter_upwards [h] with ω hω
      rw [hω]
    have split (V : Sample d m → Fin d → ℝ) (hv : Measurable V) :
        (∫⁻ ω, ENNReal.ofReal (sqNorm (V ω)) ∂P) = ∑ i, E₂ (fun ω => V ω i) := by
      simp only [sqNorm, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      exact lintegral_finsetSum _ fun i _ => ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hv).pow_const 2)
    have project (v : Sample d m → V) (hv : Measurable v) (hv2 : MemLp v 2 P) :
        E (v - P[v | S ()]) + E (P[v | S ()]) = E v := by
      have mc : Measurable (P[v | S ()]) := (stronglyMeasurable_condExp.mono ms).measurable
      unfold E
      rw [split _ (hv.sub mc), split _ mc, split _ hv, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have ui := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_condExp_comm
        (m := S ()) (hv2.integrable one_le_two)
      exact (congrArg₂ (· + ·) (congrE (Filter.EventuallyEq.rfl.sub ui)) (congrE ui)).trans
        (decomp _ (hv2.eval i))
    have mR : Measurable R := he.1.sub (lin q)
    have mZ : Measurable Z := (lin q).comp ((lin A).comp lawZ.measurable)
    have eR : E CR ≤ E (R ∘ Y) :=
      (le_add_left le_rfl).trans_eq (project _ (mR.comp lawY.measurable) hR)
    have eCZ : E (CZ - Z) ≤ E (Z - T) := by
      have hsub := condExp_sub (hZ.integrable one_le_two) (hT.integrable one_le_two) (S ())
      rw [condExp_of_stronglyMeasurable ms mt.stronglyMeasurable (hT.integrable one_le_two)] at hsub
      have hproj := project _ (mZ.sub (mt.mono ms le_rfl)) (hZ.sub hT)
      refine le_trans ?_ ((le_add_right le_rfl).trans_eq hproj)
      apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [hsub] with w hw
      simp only [Pi.sub_apply] at hw ⊢
      rw [hw]
      unfold sqNorm
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      change (CZ w i - Z w i)^2 = (Z w i - T w i - (CZ w i - T w i))^2
      ring
    have opBound (x : V) : sqNorm (A.mulVec x) ≤ opNorm A ^ 2 * sqNorm x := by
      let L := A.toEuclideanLin.toContinuousLinearMap
      have normSq (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ^ 2 = sqNorm (WithLp.ofLp v) :=
        EuclideanSpace.real_norm_sq_eq v
      have ball : ((fun x : V => Real.sqrt (sqNorm (A.mulVec x))) '' {x | sqNorm x ≤ 1}) =
          ((fun v : EuclideanSpace ℝ (Fin d) => ‖L v‖) '' Metric.closedBall 0 1) := by
        ext t
        constructor
        · rintro ⟨v,hv,rfl⟩
          refine ⟨WithLp.toLp 2 v, Metric.mem_closedBall.mpr ?_, ?_⟩
          · rw [dist_zero_right]
            change sqNorm v ≤ 1 at hv
            exact (sq_le_one_iff₀ (norm_nonneg _)).mp ((normSq (WithLp.toLp 2 v)).le.trans hv)
          · change ‖L (WithLp.toLp 2 v)‖ = Real.sqrt (sqNorm (WithLp.ofLp (L (WithLp.toLp 2 v))))
            rw [← normSq, Real.sqrt_sq (norm_nonneg _)]
        · rintro ⟨v,hv,rfl⟩
          refine ⟨WithLp.ofLp v, ?_, ?_⟩
          · change sqNorm (WithLp.ofLp v) ≤ 1
            rw [← normSq]
            have := Metric.mem_closedBall.mp hv
            rw [dist_zero_right] at this
            exact (sq_le_one_iff₀ (norm_nonneg v)).mpr this
          · change Real.sqrt (sqNorm (WithLp.ofLp (L v))) = _
            rw [← normSq, Real.sqrt_sq (norm_nonneg _)]
      have ho : opNorm A = ‖L‖ := by rw [opNorm, ball, L.sSup_unitClosedBall_eq_norm]
      change sqNorm (WithLp.ofLp (L (WithLp.toLp 2 x))) ≤ _ * sqNorm (WithLp.ofLp (WithLp.toLp 2 x))
      rw [← normSq, ← normSq, ho, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
    have rot (v : V) : sqNorm (q.mulVec v) = sqNorm v := by
      simp only [sqNorm, pow_two]
      change dotProduct (q.mulVec v) (q.mulVec v) = dotProduct v v
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp Q.property, Matrix.one_mulVec]
    have cur (w : Sample d m) : sqNorm ((Z - T) w) ≤ opNorm A ^ 2 * sqNorm (R (z w)) := by
      simp only [Pi.sub_apply, Z, T, ← Matrix.mulVec_sub, rot]
      apply (opBound _).trans
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← rot (z w - q.transpose.mulVec (e (z w))), Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff _ _).mp Q.property, Matrix.one_mulVec]
      apply le_of_eq
      unfold R sqNorm
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    let H := ∫⁻ x, ENNReal.ofReal (sqNorm (R x)) ∂(stdGauss d)
    have er' : E CR ≤ H := eR.trans_eq (lawY.lintegral_comp (sqM.comp mR))
    have ez' : E (CZ - Z) ≤ ENNReal.ofReal (opNorm A ^ 2) * H := by
      apply eCZ.trans
      calc
        _ ≤ ∫⁻ w, ENNReal.ofReal (opNorm A ^ 2) * ENNReal.ofReal (sqNorm (R (z w))) ∂P :=
          lintegral_mono fun w => (ENNReal.ofReal_le_ofReal (cur w)).trans_eq (ENNReal.ofReal_mul (sq_nonneg _))
        _ = _ := (lintegral_const_mul _ ((sqM.comp mR).comp lawZ.measurable)).trans
          (congrArg (ENNReal.ofReal (opNorm A ^ 2) * ·) (lawZ.lintegral_comp (sqM.comp mR)))
    let Cost := fun w : V × (Fin m → ℝ) => F (e w.1) w.2 - q.mulVec (A.mulVec w.1 + B.mulVec w.2)
    have mCost : Measurable Cost := ((hFc.1 F hF).comp ((he.1.comp measurable_fst).prodMk measurable_snd)).sub
      ((lin q).comp (((lin A).comp measurable_fst).add ((lin B).comp measurable_snd)))
    have mG : Measurable G := (hFc.1 F hF).comp mo
    have mU : Measurable U := (stronglyMeasurable_condExp.mono ms).measurable
    have mCR : Measurable CR := (stronglyMeasurable_condExp.mono ms).measurable
    have mCZ : Measurable CZ := (stronglyMeasurable_condExp.mono ms).measurable
    have nn (v : V) : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let cost := fun v : Sample d m → V => fun w => ENNReal.ofReal (sqNorm (v w))
    have bound : E (Cost ∘ Prod.fst) ≤ 3 * (E (G - U) + E CR + E (CZ - Z)) := by
      calc
        _ ≤ ∫⁻ w, (3:ENNReal) * ((cost (G - U) w + cost CR w) + cost (CZ - Z) w) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [decompU] with w hw
          have eq : Cost w.1 = (G - U) w + CR w + (CZ - Z) w := by
            change G w - q.mulVec (A.mulVec (z w) + B.mulVec (a w)) = G w - U w + CR w + (CZ w - Z w)
            rw [Matrix.mulVec_add, hw]
            change G w - (Z w + B' w) = G w - (CR w + CZ w + B' w) + CR w + (CZ w - Z w)
            abel
          change ENNReal.ofReal (sqNorm (Cost w.1)) ≤ _
          rw [eq]
          apply (ENNReal.ofReal_le_ofReal (pointwise _ _ _)).trans_eq
          simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
            ENNReal.ofReal_add (add_nonneg (nn _) (nn _)) (nn _), ENNReal.ofReal_add (nn _) (nn _), cost] <;> norm_num
        _ = _ := by
          have m1 : Measurable (cost (G - U)) := sqM.comp (mG.sub mU)
          have m2 : Measurable (cost CR) := sqM.comp mCR
          rw [lintegral_const_mul' _ _ (by norm_num)]
          have madd : Measurable (fun w => cost (G - U) w + cost CR w) := m1.add m2
          rw [lintegral_add_left madd, lintegral_add_left m1]
    let η := D / ENNReal.ofReal (repMargin A B μ)
    have hhQ : H ≤ 2 * η := by simpa only [ENNReal.ofReal_ofNat] using hQ
    have small3 : (3 : ENNReal) ≤ ENNReal.ofReal 32 := by norm_num
    have small6 : (6 : ENNReal) ≤ ENNReal.ofReal 32 := by norm_num
    change (∫⁻ w, ENNReal.ofReal (sqNorm (Cost w)) ∂μ) ≤ _
    refine le_trans (le_of_eq ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp (sqM.comp mCost)).symm) ?_
    apply bound.trans
    let K := ENNReal.ofReal (opNorm A ^ 2)
    calc
      _ ≤ 3 * (E (G - U) + 2 * η + K * (2 * η)) :=
        mul_le_mul_right (add_le_add (add_le_add_right (er'.trans hhQ) _)
          (ez'.trans (mul_le_mul_right hhQ K))) _
      _ = 3 * E (G - U) + 6 * (1 + K) * η := by ring
      _ ≤ ENNReal.ofReal 32 * E (G - U) + ENNReal.ofReal 32 * (1 + K) * η :=
        add_le_add (mul_le_mul_left small3 _) (mul_le_mul_left (mul_le_mul_left small6 _) _)
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32), ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one] <;> rfl
  classical
  intro d m A B μ ν hpol htr e he hrep Δ hΔ0 hΔ
  let γ := stdGauss d
  let M := linCoef e
  have coord (i : Fin d) : MemLp (fun z : Fin d → ℝ => z i) 2 γ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  have gram (i j : Fin d) : ∫ z, z i * z j ∂γ = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [γ, stdGauss, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin d => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin d) (z : Fin d → ℝ) => z k) γ :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, γ, stdGauss, integral_eval]
  have mp : MeasurePreserving e γ γ := ⟨he.1, he.2⟩
  have hL2 (i : Fin d) : MemLp (fun z => e z i) 2 γ := (coord i).comp_measurePreserving mp
  have gap : (d : ℝ) - hermEnergy1 e ≤ Δ / repMargin A B μ := by
    classical
    by_cases hd : d = 0
    · subst d
      simpa [hermEnergy1] using div_nonneg hΔ0 hrep.le
    haveI : NeZero d := ⟨hd⟩
    let obs := fun ω : Sample d m => (e ω.1.1, ω.1.2)
    have hcp : StronglyMeasurable[MeasurableSpace.comap obs inferInstance] (condPred A B μ ν e) :=
      stronglyMeasurable_condExp
    have hy : MeasurePreserving (fun ω : Sample d m => e (nextState A B ω)) (μ.prod ν) (stdGauss d) :=
      (show MeasurePreserving e _ _ from ⟨he.1, he.2⟩).comp
        (show MeasurePreserving (nextState A B) _ _ from ⟨by unfold nextState; fun_prop, htr.stationary⟩)
    have hmoment : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simpa using hv
    let := hpol.isGaussian
    let := htr.isGaussian_noise
    let P := μ.prod ν
    let Y := fun ω : Sample d m => e (nextState A B ω)
    let U := condPred A B μ ν e
    have hY : MemLp Y 2 P := by
      apply MemLp.of_eval
      intro i
      exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
        ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp hy)
    have hmin : 0 < lamMin (repCov A B μ) := by
      unfold repMargin at hrep
      exact (sq_nonneg _).trans_lt (sub_pos.mp hrep)
    let R := repCov A B μ
    let q := fun x : Fin d → ℝ => ∑ i, x i * R.mulVec x i
    let S := q '' {x | sqNorm x = 1}
    have bound : BddAbove S := by
      have cont : Continuous q := by dsimp [q, Matrix.mulVec, dotProduct]; fun_prop
      apply ((isCompact_Icc (a := fun _ : Fin d => (-1 : ℝ)) (b := fun _ => (1 : ℝ))).image cont).bddAbove.mono
      apply Set.image_mono
      intro x hx
      have per (i : Fin d) : x i ^ 2 ≤ 1 := by
        change sqNorm x = 1 at hx
        rw [← hx]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hb (i) := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (per i))
      exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
    have diagonal (i : Fin d) : R i i ∈ S := by
      refine ⟨Pi.single i 1, ?_, ?_⟩
      · simp [sqNorm, Pi.single_apply]
      · simp [q, Matrix.mulVec, dotProduct, Pi.single_apply]
    have extremes : lamMin R ≤ lamMax R :=
      (csInf_le (show BddBelow S by
        by_contra hf
        exact hmin.ne' (Real.sInf_of_not_bddBelow hf)) (diagonal 0)).trans
          (le_csSup bound (diagonal 0))
    have hmax : lamMax R < 1 := by
      change 0 < lamMin R - lamMax R ^ 2 at hrep
      nlinarith only [hrep, extremes, sq_nonneg (lamMax R - 1)]
    have ho : 0 ≤ optValue A B μ := by
      apply sub_nonneg.mpr
      calc
        R.trace ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (le_csSup bound (diagonal i)).trans hmax.le
        _ = _ := by simp
    have hloss : condLoss A B μ ν e ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hΔ
    let signal : ((Fin d → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin d → ℝ) :=
      A.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) +
      B.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ _ _)
    have sigMean : ∫ w, signal w ∂μ = 0 := by
      rw [signal.integral_comp_comm IsGaussian.integrable_fun_id, hpol.centered, map_zero]
    let eval (i : Fin d) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
    have sig0 (i : Fin d) : ∫ w, signal w i ∂μ = 0 := by
      rw [show (∫ w, signal w i ∂μ) = (eval i) (∫ w, signal w ∂μ) from
        (eval i).integral_comp_comm (signal.integrable_comp IsGaussian.integrable_fun_id),
        sigMean, map_zero]
    have noise0 (i : Fin d) : ∫ n, n i ∂ν = 0 := by
      rw [show (∫ n, n i ∂ν) = (eval i) (∫ n, n ∂ν) from
        (eval i).integral_comp_comm IsGaussian.integrable_fun_id, htr.centered_noise, map_zero]
    have covSignal (i j : Fin d) : repCov A B μ i j = ∫ w, signal w i * signal w j ∂μ := by
      change (∫ w, (signal w i - ∫ v, signal v i ∂μ) * (signal w j - ∫ v, signal v j ∂μ) ∂μ) = _
      rw [sig0, sig0]
      simp
    have copyCov (i j : Fin d) : (∫ w, ∫ nn, nextState A B (w,nn.1) i *
          nextState A B (w,nn.2) j ∂ν.prod ν ∂μ) = repCov A B μ i j := by
      rw [covSignal]
      apply integral_congr_ae
      filter_upwards with w
      rw [integral_prod_mul (fun n => nextState A B (w,n) i) (fun n => nextState A B (w,n) j)]
      have hmarg (k : Fin d) : ∫ n, nextState A B (w,n) k ∂ν = signal w k := by
        change (∫ n, signal w k + n k ∂ν) = _
        rw [integral_add (f := fun _ => signal w k) (g := fun n : Fin d → ℝ => n k) (integrable_const _) (IsGaussian.integrable_dual ν (eval k)),
          noise0, integral_const]
        simp
      rw [hmarg, hmarg]
    let P₂ := μ.prod (ν.prod ν)
    let V := Fin d → ℝ
    let U₀ := (Fin d → ℝ) × (Fin m → ℝ)
    let base := signal.comp (ContinuousLinearMap.fst ℝ U₀ (V × V))
    let noises := ContinuousLinearMap.snd ℝ U₀ (V × V)
    let X₁ := base + (ContinuousLinearMap.fst ℝ V V).comp noises
    let X₂ := base + (ContinuousLinearMap.snd ℝ V V).comp noises
    let pair := X₁.prod X₂
    let Q := P₂.map pair
    have gaussPair : IsGaussian Q := isGaussian_map pair
    have pairLaw : MeasurePreserving pair P₂ Q := ⟨pair.measurable, rfl⟩
    have stat : MeasurePreserving (nextState A B) P (stdGauss d) :=
      ⟨by unfold nextState; fun_prop, htr.stationary⟩
    have fstCopy : MeasurePreserving X₁ P₂ (stdGauss d) :=
      stat.comp ((MeasurePreserving.id μ).prod (measurePreserving_fst (μ := ν) (ν := ν)))
    have sndCopy : MeasurePreserving X₂ P₂ (stdGauss d) :=
      stat.comp ((MeasurePreserving.id μ).prod (measurePreserving_snd (μ := ν) (ν := ν)))
    have pairInt (f g : V → ℝ) (hf : MemLp f 2 (stdGauss d)) (hg : MemLp g 2 (stdGauss d))
        (mf : Measurable f) (mg : Measurable g) :
        (∫ p, f p.1 * g p.2 ∂Q) =
        ∫ w, ∫ nn, f (nextState A B (w,nn.1)) * g (nextState A B (w,nn.2)) ∂ν.prod ν ∂μ := by
      rw [show Q = P₂.map pair from rfl, integral_map (f := fun p : V × V => f p.1 * g p.2) pair.measurable.aemeasurable
        ((mf.comp measurable_fst).mul (mg.comp measurable_snd)).aestronglyMeasurable]
      exact integral_prod _ ((hf.comp_measurePreserving fstCopy).integrable_mul
        (hg.comp_measurePreserving sndCopy))
    have cross (i j : Fin d) : ∫ p, p.1 i * p.2 j ∂Q = repCov A B μ i j :=
      (pairInt _ _ (coord i) (coord j) (measurable_pi_apply i) (measurable_pi_apply j)).trans (copyCov i j)
    have p₁ : MeasurePreserving Prod.fst Q γ := by
      refine ⟨measurable_fst, ?_⟩
      rw [← pairLaw.map_eq, Measure.map_map measurable_fst pair.measurable]
      exact fstCopy.map_eq
    have p₂ : MeasurePreserving Prod.snd Q γ := by
      refine ⟨measurable_snd, ?_⟩
      rw [← pairLaw.map_eq, Measure.map_map measurable_snd pair.measurable]
      exact sndCopy.map_eq
    have sym : R.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      unfold R repCov covMat
      apply integral_congr_ae
      exact .of_forall fun w => mul_comm _ _
    have upper := gaussianPairBound R sym hmin hmax e he Q p₁ p₂ cross bound coord gram hmoment
    obtain ⟨f, hf, hfac⟩ := hcp.exists_eq_measurable_comp
    let D := Y - U
    have err (i : Fin d) : MemLp (fun ω => D ω i) 2 P := (hY.sub (show MemLp U 2 P from hY.condExp one_le_two)).eval i
    have lower (i : Fin d) : 1 ≤ (∫ ω, (D ω i)^2 ∂P) + ∫ p, e p.1 i * e p.2 i ∂Q := by
      have hi := (hY.eval i).integrable_sq
      have htot : ∫ ω, (Y ω i)^2 ∂P = 1 := by
        have mp := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp hy
        have h := integral_map (μ := P) mp.measurable.aemeasurable (f := fun t : ℝ => t^2) (by fun_prop)
        rw [mp.map_eq] at h
        exact h.symm.trans hmoment
      rw [← htot, integral_prod _ hi, integral_prod _ (err i).integrable_sq,
          pairInt _ _ (hL2 i) (hL2 i) ((measurable_pi_apply i).comp he.1) ((measurable_pi_apply i).comp he.1),
          ← integral_add (f := fun w => ∫ n, (D (w,n) i)^2 ∂ν)
            (g := fun w => ∫ nn, Y (w,nn.1) i * Y (w,nn.2) i ∂ν.prod ν)
            (err i).integrable_sq.integral_prod_left
            (((hL2 i).comp_measurePreserving fstCopy).integrable_mul ((hL2 i).comp_measurePreserving sndCopy)).integral_prod_left]
      apply integral_mono_ae hi.integral_prod_left ((err i).integrable_sq.integral_prod_left.add
        (((hL2 i).comp_measurePreserving fstCopy).integrable_mul ((hL2 i).comp_measurePreserving sndCopy)).integral_prod_left)
      filter_upwards [hi.prod_right_ae] with w hw
      let t := fun n => Y (w,n) i
      let c := f (e w.1,w.2) i
      have mt : Measurable t := (measurable_pi_apply i).comp (hy.measurable.comp (measurable_const.prodMk measurable_id))
      have ht : MemLp t 2 ν := (memLp_two_iff_integrable_sq mt.aestronglyMeasurable).mpr hw
      have dt (n) : D (w,n) i = t n - c := by
        change Y (w,n) i - condPred A B μ ν e (w,n) i = _
        rw [hfac]
        rfl
      change (∫ n, (t n)^2 ∂ν) ≤ (∫ n, (D (w,n) i)^2 ∂ν) + ∫ nn, t nn.1 * t nn.2 ∂ν.prod ν
      simp_rw [dt]
      rw [integral_prod_mul t t]
      have hvar := variance_le_expectation_sq (μ := ν) (mt.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := c)))
      change variance (fun n => t n - c) ν ≤ ∫ n, (t n - c)^2 ∂ν at hvar
      rw [variance_sub_const mt.aestronglyMeasurable, variance_eq_sub ht] at hvar
      simp only [Pi.pow_apply] at hvar
      linarith only [hvar, sq (∫ n, t n ∂ν)]
    have lo := Finset.sum_le_sum (s := Finset.univ) fun i _ => lower i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at lo
    have lossEq : (condLoss A B μ ν e).toReal = ∑ i, ∫ ω, (D ω i)^2 ∂P := by
      change (∫⁻ ω, ENNReal.ofReal (∑ i, (D ω i)^2) ∂P).toReal = _
      rw [← ofReal_integral_eq_lintegral_ofReal, ENNReal.toReal_ofReal]
      · exact integral_finsetSum _ fun i _ => (err i).integrable_sq
      · exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact integrable_finsetSum _ fun i _ => (err i).integrable_sq
      · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have risk := (ENNReal.toReal_le_toReal hloss (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mpr hΔ
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ho, ENNReal.toReal_ofReal hΔ0, lossEq] at risk
    apply (le_div_iff₀ hrep).2
    change _ ≤ (d : ℝ) - R.trace + Δ at risk
    change _ * (lamMin R - lamMax R^2) ≤ Δ
    linarith only [lo, upper, risk]
  have rounding : ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      (∫⁻ z, ENNReal.ofReal (sqNorm (e z - Q.val.mulVec z)) ∂stdGauss d) ≤
        ENNReal.ofReal (2 * ((d : ℝ) - hermEnergy1 e)) := by
    clear * - hL2 gram M mp coord
    have herm : (M*M.transpose).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
    let U : Matrix (Fin d) (Fin d) ℝ := herm.eigenvectorUnitary
    have hu : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := herm.eigenvectorUnitary.property
    have u1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hu
    have u2 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hu
    let B : Matrix (Fin d) (Fin d) ℝ := U.transpose * M
    let eig := herm.eigenvalues
    have BB : B * B.transpose = Matrix.diagonal eig := by
      dsimp only [B]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc U.transpose M]
      have H := herm.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at H
      exact H
    let row (i : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (B i)
    have prod (i j : Fin d) : inner ℝ (row i) (row j) = Matrix.diagonal eig j i := by
      simpa [row, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply] using
        congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A j i) BB
    let s (i : Fin d) := ‖row i‖
    have sd (i : Fin d) : s i ^ 2 = eig i := by
      simpa [s, real_inner_self_eq_norm_sq] using prod i i
    let good : Set (Fin d) := {i | s i ≠ 0}
    let w (i : Fin d) := (s i)⁻¹ • row i
    have onb : Orthonormal ℝ (good.domRestrict w) := by
      rw [orthonormal_iff_ite]
      intro i j
      change inner ℝ ((s i)⁻¹ • row i) ((s j)⁻¹ • row j) = _
      rw [real_inner_smul_left, real_inner_smul_right, prod]
      by_cases e : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq, ← sd, if_pos rfl]
        field_simp [show s i ≠ 0 from i.property] <;> simp
      · have ne : (j : Fin d) ≠ i := fun h => e (Subtype.ext h.symm)
        simp [Matrix.diagonal_apply, ne, e]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d)) onb
    have scale (i : Fin d) : s i • b i = row i := by
      by_cases hi : s i = 0
      · have hz : row i = 0 := norm_eq_zero.mp hi
        simp [hi, hz]
      · rw [hb i hi]
        simp [w, smul_smul, hi]
    let V : Matrix (Fin d) (Fin d) ℝ := fun i j => b i j
    have vv : V * V.transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      simpa [V, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, eq_comm] using b.inner_eq_ite j i
    have bv : B = Matrix.diagonal s * V := by
      ext i j
      rw [Matrix.diagonal_mul]
      simpa [V, row] using
        (congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) (scale i)).symm
    let Q := U * V
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
      dsimp only [Q]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, vv, one_mul, u1]
    refine ⟨⟨Q,hQ⟩, ?_⟩
    let X (z : Fin d → ℝ) := U.transpose.mulVec (e z)
    let Y (z : Fin d → ℝ) := V.mulVec z
    have lp (H : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
        MemLp (fun z => H.mulVec z i) 2 γ := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact memLp_finsetSum _ fun k _ => (coord k).const_mul _
    have lx (i : Fin d) : MemLp (fun z => X z i) 2 γ := (lp U.transpose i).comp_measurePreserving mp
    have ly (i : Fin d) : MemLp (fun z => Y z i) 2 γ := lp V i
    have normRow (H : Matrix (Fin d) (Fin d) ℝ) (hh : H * H.transpose = 1) (i : Fin d) :
        (∫ z, H.mulVec z i ^ 2 ∂γ) = 1 := by
      have h := mixedMoment γ id id coord coord H H 1 (fun i j => (gram i j).trans Matrix.one_apply.symm) i i
      simpa [pow_two, hh] using h
    have xx (i : Fin d) : (∫ z, X z i ^ 2 ∂γ) = 1 := by
      have t := integral_map (μ := γ) mp.measurable.aemeasurable
        (f := fun z => U.transpose.mulVec z i ^ 2) (by rw [mp.map_eq]; exact (lp U.transpose i).integrable_sq.aestronglyMeasurable)
      rw [mp.map_eq] at t
      exact t.symm.trans (normRow _ (by simpa using u2) i)
    have xy (i : Fin d) : (∫ z, X z i * Y z i ∂γ) = s i := by
      have t := mixedMoment γ e id hL2 coord U.transpose V M (fun _ _ => rfl) i i
      change _ = (B * V.transpose) i i at t
      simpa [bv, Matrix.mul_assoc, vv] using t
    have err (t : ℝ) (i : Fin d) :
        (∫ z, (X z i - t * Y z i)^2 ∂γ) = 1 - 2*t*s i + t^2 := by
      have ex (z : Fin d → ℝ) : (X z i - t * Y z i)^2 =
          (X z i ^ 2 - (2*t)*(X z i * Y z i)) + t^2 * Y z i ^ 2 := by ring
      simp_rw [ex]
      have hc := ((lx i).integrable_mul (ly i)).const_mul (2*t)
      rw [integral_add (f := fun z => X z i ^ 2 - (2*t)*(X z i * Y z i)) (g := fun z => t^2 * Y z i ^ 2) ((lx i).integrable_sq.sub hc) ((ly i).integrable_sq.const_mul _),
        integral_sub (f := fun z => X z i ^ 2) (g := fun z => (2*t)*(X z i * Y z i)) (lx i).integrable_sq hc, integral_const_mul, integral_const_mul, xy, xx,
        show (∫ z, Y z i ^ 2 ∂γ) = 1 from normRow V vv i, mul_one]
    have small (i : Fin d) : s i ≤ 1 := by
      have hn := (integral_nonneg (μ := γ) (fun z => sq_nonneg (X z i - 1 * Y z i))).trans_eq (err 1 i)
      linarith
    have rot (x : Fin d → ℝ) : sqNorm (U.transpose.mulVec x) = sqNorm x := by
      simp only [sqNorm, pow_two]
      change dotProduct (U.transpose.mulVec x) (U.transpose.mulVec x) = dotProduct x x
      rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, u1, Matrix.one_mulVec]
    have cost (H : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ)
        (ha : U.transpose * H = Matrix.diagonal a * V) :
        (∫⁻ z, ENNReal.ofReal (sqNorm (e z - H.mulVec z)) ∂γ) =
          ENNReal.ofReal (∑ i, (1 - 2*a i*s i + (a i)^2)) := by
      have pt (z : Fin d → ℝ) : sqNorm (e z - H.mulVec z) =
          ∑ i, (X z i - a i * Y z i)^2 := by
        rw [← rot, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec z (Matrix.diagonal a) V]
        simp only [X,Y,sqNorm,Pi.sub_apply,Matrix.mulVec_diagonal]
      simp_rw [pt]
      have hi (i : Fin d) : Integrable (fun z => (X z i - a i * Y z i)^2) γ :=
        ((lx i).sub ((ly i).const_mul _)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hi i)
        (.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _), integral_finsetSum _ fun i _ => hi i]
      simp_rw [err]
    have trB : (B * B.transpose).trace = (M * M.transpose).trace := by
      dsimp only [B]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc M, Matrix.trace_mul_comm, Matrix.mul_assoc, u1, mul_one]
    have energy : (∑ i, (s i)^2) = hermEnergy1 e := by
      rw [BB, Matrix.trace_diagonal] at trB
      simp_rw [sd]
      simpa only [hermEnergy1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two, M] using trB
    change (∫⁻ z, ENNReal.ofReal (sqNorm (e z - Q.mulVec z)) ∂γ) ≤ _
    rw [cost Q (fun _ => 1) (by simp [Q, ← Matrix.mul_assoc, u2])]
    apply ENNReal.ofReal_le_ofReal
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin d) _ =>
      show 1 - 2*1*s i + (1:ℝ)^2 ≤ 2*(1 - s i ^ 2) by
        nlinarith only [mul_nonneg (show 0 ≤ s i from norm_nonneg _) (sub_nonneg.mpr (small i))])
    simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, energy] using bound
  obtain ⟨Q,hQ⟩ := rounding
  exact ⟨Q,hQ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left gap (by norm_num)))⟩

end ControlledWorldModels
