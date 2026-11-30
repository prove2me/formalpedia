-- Prove2me | solution 1 for ControlledWorldModels.counterfactual_error_amplification
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:22:46.965434+00:00
-- url     : https://prove2.me/submissions/7686edae-19cf-4a6d-8fb2-ffbdb93bb651

import Mathlib
import Definitions.hex_d2.hex_4c.Def_ControlledWorldModels_Basic

open MeasureTheory ProbabilityTheory

namespace ControlledWorldModels

theorem _root_.solution {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (μ : Measure ((Fin d → ℝ) × (Fin m → ℝ))) (ν : Measure (Fin d → ℝ))
    (hpol : IsJointGaussianPolicy μ) (htr : IsStationaryTransition A B μ ν)
    (Fc : Set ((Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ)) (hFc : IsRichPredictorClass A B μ ν Fc)
    (hrep : 0 < repMargin A B μ) (hexc : 0 < transMargin μ)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (hcls : ∀ D : Matrix (Fin d) (Fin m) ℝ,
      (fun y a => trueMean A B (Q : Matrix (Fin d) (Fin d) ℝ) y a +
        D.mulVec (a - condMeanAct μ ((Q : Matrix (Fin d) (Fin d) ℝ).transpose.mulVec y))) ∈ Fc)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ F ∈ Fc, Continuous (Function.uncurry F) ∧
      onPolicyExcess A B μ ν (Q : Matrix (Fin d) (Fin d) ℝ) F = ENNReal.ofReal δ ∧
      cfError A B μ (Q : Matrix (Fin d) (Fin d) ℝ) F = ENNReal.ofReal (δ / transMargin μ) := by
  classical
  have hrot (z : Fin d → ℝ) :
      (Q.val.transpose).mulVec (Q.val.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec]
    have horth : Q.val.transpose * Q.val = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.UnitaryGroup.star_mul_self Q
    rw [horth, Matrix.one_mulVec]
  have herr (D : Matrix (Fin d) (Fin m) ℝ) (z : Fin d → ℝ) (η : Fin m → ℝ) :
      trueMean A B Q.val (Q.val.mulVec z) (condMeanAct μ z + η) +
        D.mulVec ((condMeanAct μ z + η) - condMeanAct μ (Q.val.transpose.mulVec (Q.val.mulVec z))) -
        trueMean A B Q.val (Q.val.mulVec z) (condMeanAct μ z + η) = D.mulVec η := by
    rw [hrot]
    abel_nf
  let perturb (D : Matrix (Fin d) (Fin m) ℝ) := fun y a =>
    trueMean A B Q.val y a + D.mulVec (a - condMeanAct μ (Q.val.transpose.mulVec y))
  have hcont (D) : Continuous (Function.uncurry (perturb D)) := by
    unfold perturb Function.uncurry trueMean condMeanAct
    fun_prop
  have hcf (D) : cfError A B μ Q.val (perturb D) =
      ∫⁻ p : (Fin d → ℝ) × (Fin m → ℝ), ENNReal.ofReal (sqNorm (D.mulVec p.2)) ∂((stdGauss d).prod (stdGauss m)) := by
    apply lintegral_congr_ae
    exact .of_forall fun p => congrArg (fun v => ENNReal.ofReal (sqNorm v)) (herr D p.1 p.2)
  suffices hs : ∃ D, onPolicyExcess A B μ ν Q.val (perturb D) = ENNReal.ofReal δ ∧
      (∫⁻ p : (Fin d → ℝ) × (Fin m → ℝ), ENNReal.ofReal (sqNorm (D.mulVec p.2)) ∂((stdGauss d).prod (stdGauss m))) =
        ENNReal.ofReal (δ / transMargin μ) by
    obtain ⟨D, hd, hv⟩ := hs
    exact ⟨_, hcls D, hcont D, hd, (hcf D).trans hv⟩
  have coord {n : ℕ} (i : Fin n) : MemLp (fun z : Fin n → ℝ => z i) 2 (stdGauss n) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have gram {n : ℕ} (i j : Fin n) : ∫ z, z i * z j ∂(stdGauss n) = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [stdGauss, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin n => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin n) (z : Fin n → ℝ) => z k) (stdGauss n) :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, stdGauss, integral_eval]
  let W := (Fin d → ℝ) × (Fin m → ℝ)
  letI := hpol.isGaussian
  let Z := ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin m → ℝ)
  let U := ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin m → ℝ)
  let K : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j => ∫ w, w.2 i * w.1 j ∂μ
  let G := K.mulVecLin.toContinuousLinearMap.comp Z
  let R := U - G
  have lp {n : ℕ} (L : W →L[ℝ] (Fin n → ℝ)) (i : Fin n) :
      MemLp (fun w => L w i) 2 μ := (L.comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).eval i
  have mean {n : ℕ} (L : W →L[ℝ] (Fin n → ℝ)) (i : Fin n) : ∫ w, L w i ∂μ = 0 := by
    let l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp L
    change ∫ w, l w ∂μ = 0
    rw [l.integral_comp_comm IsGaussian.integrable_fun_id, hpol.centered, map_zero]
  have smp : MeasurePreserving Prod.fst μ (stdGauss d) := ⟨measurable_fst,hpol.state_law⟩
  have zg (j k : Fin d) : ∫ w, Z w j * Z w k ∂μ = if j=k then 1 else 0 := by
    rw [← gram j k, ← smp.map_eq, integral_map measurable_fst.aemeasurable (by fun_prop)]
    all_goals rfl
  have rg0 (i : Fin m) (j : Fin d) : ∫ w, R w i * Z w j ∂μ = 0 := by
    change (∫ w, (U w i - K.mulVec (Z w) i) * Z w j ∂μ) = 0
    simp_rw [sub_mul]
    rw [integral_sub (f := fun w : W => U w i * Z w j) (g := fun w : W => K.mulVec (Z w) i * Z w j) ((lp U i).integrable_mul (lp Z j)) ((lp G i).integrable_mul (lp Z j))]
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum (f := fun k (w : W) => K i k * (Z w k * Z w j)) _ fun k _ =>
      ((lp Z k).integrable_mul (lp Z j)).const_mul _]
    have term (k : Fin d) : (∫ w : W, K i k * (Z w k * Z w j) ∂μ) =
        if k=j then K i k else 0 := by
      rw [integral_const_mul, zg]
      split <;> simp
    change K i j - (∑ k, ∫ w : W, K i k * (Z w k * Z w j) ∂μ) = 0
    simp [term]
  have joint : HasGaussianLaw (fun w => (R w, Z w)) μ :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable (R.prod Z) (R.prod Z).measurable
  have ind : IndepFun R Z μ := joint.indepFun_of_covariance_eval (fun i j => by
    rw [covariance_eq_sub (lp R i) (lp Z j), mean, zero_mul, sub_zero]
    exact rg0 i j)
  let S := fun (_ : Unit) => MeasurableSpace.comap (Prod.fst : W → Fin d → ℝ) inferInstance
  have cle : (S ()) ≤ (inferInstance : MeasurableSpace W) := measurable_fst.comap_le
  have cond (i : Fin m) : condExp (S ()) μ (fun w : W => w.2 i) =ᵐ[μ] fun w => condMeanAct μ w.1 i := by
    let f := fun w : W => R w i
    have hi : IndepFun f Z μ := ind.comp (measurable_pi_apply i) measurable_id
    have hz := condExp_indep_eq (μ := μ) (f := f) ((measurable_pi_apply i).comp R.measurable).comap_le cle
      (Measurable.of_comap_le (le_refl _)).stronglyMeasurable hi
    have hg : StronglyMeasurable[(S ())] (fun w => G w i) :=
      (((measurable_pi_apply i).comp K.mulVecLin.toContinuousLinearMap.measurable).comp
        (Measurable.of_comap_le (le_refl (S ())))).stronglyMeasurable
    have he := condExp_sub (m := (S ())) ((lp U i).integrable one_le_two) ((lp G i).integrable one_le_two)
    rw [condExp_of_stronglyMeasurable cle hg ((lp G i).integrable one_le_two)] at he
    filter_upwards [he, hz] with w h1 h2
    change condExp (S ()) μ f w = condExp (S ()) μ (fun w : W => w.2 i) w - G w i at h1
    change condExp (S ()) μ f w = ∫ w, R w i ∂μ at h2
    rw [mean] at h2
    exact sub_eq_zero.mp (h1.symm.trans h2)
  have cov (i j : Fin m) : ∫ w, R w i * R w j ∂μ = condActCov μ i j := by
    apply integral_congr_ae
    filter_upwards [cond i, cond j] with w hi hj
    change R w i * R w j = (w.2 i - condExp (S ()) μ (fun p : W => p.2 i) w) * (w.2 j - condExp (S ()) μ (fun p : W => p.2 j) w)
    rw [hi,hj]
    all_goals rfl
  have moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin m → ℝ)
      (hX : ∀ i, MemLp (fun w => X w i) 2 P) (v : Fin m → ℝ) :
      ∫ w, (∑ j, v j * X w j)^2 ∂P =
        ∑ i, v i * ∑ j, (∫ w, X w i * X w j ∂P) * v j := by
    have hh (i j : Fin m) : Integrable (fun w => (v i * v j) * (X w i * X w j)) P :=
      ((hX i).integrable_mul (hX j)).const_mul _
    have expn (w) : (∑ j, v j * X w j)^2 = ∑ i, ∑ j, (v i * v j) * (X w i * X w j) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [expn]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hh i j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    ring
  haveI : NeZero m := by
    constructor
    rintro rfl
    have h0 : {x : Fin 0 → ℝ | sqNorm x = 1} = ∅ := by
      ext x
      simp [sqNorm]
    have hlam : lamMin (condActCov μ) = 0 := by
      unfold lamMin
      simp [h0]
    exact hexc.ne' hlam
  haveI : NeZero d := by
    constructor
    rintro rfl
    have h0 : {x : Fin 0 → ℝ | sqNorm x = 1} = ∅ := by
      ext x
      simp [sqNorm]
    have hlam : repMargin A B μ = 0 := by
      unfold repMargin lamMin lamMax
      simp [h0]
    exact hrep.ne' hlam
  let sphere := {v : Fin m → ℝ | sqNorm v = 1}
  let ray := fun v : Fin m → ℝ => ∑ i, v i * (condActCov μ).mulVec v i
  have hc : IsCompact sphere := by
    apply (isCompact_Icc (a := fun _ : Fin m => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
    · exact isClosed_eq (by unfold sqNorm; fun_prop) continuous_const
    · intro x hx
      have per (i : Fin m) : x i ^ 2 ≤ 1 := by
        change sqNorm x = 1 at hx
        rw [← hx]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have hb (i) := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (per i))
      exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
  have ne : sphere.Nonempty := ⟨Pi.single 0 1, by simp [sphere,sqNorm, Pi.single_apply,ite_pow]⟩
  have cr : Continuous ray := by dsimp [ray]; fun_prop
  obtain ⟨v,hv,hval⟩ := (hc.image cr).sInf_mem (ne.image ray)
  change sqNorm v = 1 at hv
  change ray v = transMargin μ at hval
  let t := Real.sqrt (δ / transMargin μ)
  have ht : t^2 = δ / transMargin μ := Real.sq_sqrt (div_nonneg hδ.le hexc.le)
  let D : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun i j => if i=0 then t * v j else 0
  let dot := fun x : Fin m → ℝ => ∑ j, v j * x j
  have rank (x : Fin m → ℝ) (i : Fin d) : D.mulVec x i = if i=0 then t * dot x else 0 := by
    by_cases h : i=0 <;> simp [D, dot, Matrix.mulVec_apply_eq_sum,h, Finset.mul_sum,mul_assoc]
  have dot2 : MemLp dot 2 (stdGauss m) := memLp_finsetSum _ fun j _ => (coord j).const_mul _
  have vg : ∫ x, dot x ^2 ∂stdGauss m = 1 := by
    apply (moment (stdGauss m) id coord v).trans
    simpa [gram,ite_mul,sqNorm,pow_two] using hv
  have vr : ∫ w, dot (R w)^2 ∂μ = transMargin μ := by
    rw [show (∫ w, dot (R w)^2 ∂μ) = _ from moment μ R (lp R) v]
    simp only [cov]
    exact hval
  have prob (n : ℕ) : IsProbabilityMeasure (stdGauss n) := by unfold stdGauss; infer_instance
  letI := prob d
  letI := prob m
  refine ⟨D, ?_, ?_⟩
  swap
  · have en (x : Fin m → ℝ) : sqNorm (D.mulVec x) = t^2 * dot x^2 := by simp [sqNorm,rank,ite_pow,mul_pow]
    simp_rw [en]
    rw [lintegral_prod (f := fun p : (Fin d → ℝ) × (Fin m → ℝ) => ENNReal.ofReal (t^2 * dot p.2 ^2)) (by dsimp [dot]; fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (dot2.integrable_sq.const_mul _)
      (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul, vg,mul_one,ht]
  letI := htr.isGaussian_noise
  let N := fun x : Fin d → ℝ => Q.val.mulVec x
  let L := D.mulVecLin.toContinuousLinearMap.comp R
  have r2 := lp L
  have rm := mean L
  let u (i : Fin d) := if i=0 then δ else 0
  have rs (i) : ∫ w, L w i ^ 2 ∂μ = u i := by
    change (∫ w, D.mulVec (R w) i ^2 ∂μ) = _
    by_cases h : i=0
    · simp only [rank,h,if_true,mul_pow,integral_const_mul,vr,u,ht,div_mul_cancel₀ _ hexc.ne']
    · simp [rank,h,u]
  have n2 (i) : MemLp (fun x => N x i) 2 ν := by
    simp_rw [N, Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum _ fun j _ => ((IsGaussian.memLp_id ν 2 (by simp)).eval j).const_mul _
  have truev (z a) : trueMean A B Q.val (Q.val.mulVec z) a =
      Q.val.mulVec (A.mulVec z + B.mulVec a) := by
    simp only [trueMean, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, hrot]
  have residual (ω : Sample d m) : Q.val.mulVec (nextState A B ω) -
      trueMean A B Q.val (Q.val.mulVec ω.1.1) ω.1.2 = N ω.2 := by
    rw [truev, nextState, Matrix.mulVec_add, add_sub_cancel_left]
  have pert (ω : Sample d m) : Q.val.mulVec (nextState A B ω) -
      perturb D (Q.val.mulVec ω.1.1) ω.1.2 = N ω.2 - L ω.1 := by
    simp only [perturb, hrot, ← sub_sub, residual]
    all_goals rfl
  let P := μ.prod ν
  have nh (i) : MemLp (fun p : Sample d m => N p.2 i) 2 P :=
    (n2 i).comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := ν))
  have rh (i) : MemLp (fun p : Sample d m => L p.1 i) 2 P :=
    (r2 i).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := ν))
  have square (i) : ∫ p : Sample d m, (N p.2 i - L p.1 i)^2 ∂P =
      (∫ p : Sample d m, N p.2 i ^2 ∂P) + u i := by
    have ex (p : Sample d m) : (N p.2 i - L p.1 i)^2 =
        N p.2 i ^2 + L p.1 i ^2 - 2 * (L p.1 i * N p.2 i) := by ring
    simp_rw [ex]
    rw [integral_sub (f := fun p : Sample d m => N p.2 i ^2 + L p.1 i ^2) (g := fun p : Sample d m => 2 * (L p.1 i * N p.2 i)) ((nh i).integrable_sq.add (rh i).integrable_sq)
      (((rh i).integrable_mul (nh i)).const_mul 2), integral_add (f := fun p : Sample d m => N p.2 i ^2) (g := fun p : Sample d m => L p.1 i ^2) (nh i).integrable_sq (rh i).integrable_sq,
      integral_const_mul, integral_prod_mul (fun w => L w i) (fun x => N x i), rm,
      integral_fun_fst (fun w => L w i ^2), rs]
    simp
  have normInt (X : Sample d m → Fin d → ℝ) (hX : ∀ i, MemLp (fun p => X p i) 2 P) :
      (∫⁻ p, ENNReal.ofReal (sqNorm (X p)) ∂P) = ENNReal.ofReal (∑ i, ∫ p, X p i ^2 ∂P) := by
    unfold sqNorm
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => (hX i).integrable_sq)
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      integral_finsetSum _ fun i _ => (hX i).integrable_sq]
  unfold onPolicyExcess
  simp_rw [pert, residual]
  rw [normInt (fun p => N p.2 - L p.1) (fun i => (nh i).sub (rh i)), normInt (fun p => N p.2) nh]
  simp only [Pi.sub_apply, square, Finset.sum_add_distrib]
  have hbase : 0 ≤ ∑ i, ∫ p : Sample d m, N p.2 i ^2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun p => sq_nonneg _
  have hu (i : Fin d) : 0 ≤ u i := by dsimp [u]; split <;> positivity
  rw [ENNReal.ofReal_add hbase (Finset.sum_nonneg fun i _ => hu i), ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  simp [u, ite_pow, mul_pow]

end ControlledWorldModels
