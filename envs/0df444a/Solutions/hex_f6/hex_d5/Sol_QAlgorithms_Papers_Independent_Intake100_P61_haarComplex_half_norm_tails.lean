-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.haarComplex_half_norm_tails
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:30:54.628693+00:00
-- url     : https://prove2.me/submissions/d18205e1-e29c-4626-af79-06e17e74e806

import Definitions.hex_7c.hex_4d.Def_QAlgorithms_Papers_Independent_Intake100_P61
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory
open scoped ENNReal Topology
namespace ChiProof
abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
def energy {n : ℕ} (z : Fin n → ℝ) := ∑ i, (z i)^2
lemma oneSquare (t : ℝ) (ht : 0 < 1 - 2*t) :
    (∫ z : ℝ, exp (t*z^2) ∂gaussianReal 0 1) = exp (-log (1-2*t)/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have eq (z : ℝ) : gaussianPDFReal 0 1 z • exp (t*z^2) =
      (√(2*π))⁻¹ * exp (-((1-2*t)/2)*z^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,← exp_add]
    congr 2
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,exp_half,exp_neg,exp_log ht]
  rw [show π / ((1 - 2*t)/2) = (2*π)*(1-2*t)⁻¹ by field_simp,
    Real.sqrt_mul (show 0 ≤ 2*π by positivity),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
open Matrix WithLp QAlgorithms.Papers.Independent.Intake100.P61
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Rot (m : ℕ) := Matrix.unitaryGroup (Fin m) ℝ
variable {m : ℕ}
def act (U : Rot m) (x : Vec m) := (U : Matrix (Fin m) (Fin m) ℝ) *ᵥ x
lemma energyV (x : Vec m) : energy x = vectorSquare x := by
  simp [energy,vectorSquare,Real.norm_eq_abs,sq_abs]
lemma isoDot (U : Rot m) (x y : Vec m) : realDot (act U x) (act U y) = realDot x y := by
  let M : Matrix (Fin m) (Fin m) ℝ := U
  have e : Mᵀ * M = 1 := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact U.property.1
  change (M *ᵥ x) ⬝ᵥ M *ᵥ y = x ⬝ᵥ y
  rw [← vecMul_transpose M x,← dotProduct_mulVec,mulVec_mulVec,e,one_mulVec]
lemma self (x : Vec m) : realDot x x = vectorSquare x := by
  simp [realDot,vectorSquare,Real.norm_eq_abs,sq_abs,pow_two]
lemma isoV (U : Rot m) (x : Vec m) : vectorSquare (act U x) = vectorSquare x := by
  rw [← self,isoDot,self]
def ortho (U : Rot m) : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℝ)
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
        exact isoV U x.ofLp }
    (by
      intro y
      refine ⟨Matrix.toEuclideanLin (star (U : Matrix (Fin m) (Fin m) ℝ)) y,?_⟩
      change Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℝ) _ = _
      rw [Matrix.toEuclideanLin_apply,Matrix.toEuclideanLin_apply]
      simp only [ofLp_toLp,mulVec_mulVec,U.property.2,one_mulVec,toLp_ofLp])
lemma lawInv (U : Rot m) : (law m).map (act U) = law m := by
  have h1 := (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable
  have h2 := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable
  have h : act U = ofLp ∘ ((ortho U) ∘ toLp 2) := rfl
  rw [h,← Measure.map_map h2 ((ortho U).continuous.measurable.comp h1),
    ← Measure.map_map (ortho U).continuous.measurable h1]
  unfold law
  rw [map_pi_eq_stdGaussian,stdGaussian_map,← map_pi_eq_stdGaussian,Measure.map_map h2 h1]
  exact Measure.map_id
lemma transit (x y : Vec m) (h : ‖toLp 2 x‖ = ‖toLp 2 y‖) :
    ∃ U : Rot m, act U x = y := by
  let f := Submodule.reflection (ℝ ∙ (toLp 2 x - toLp 2 y))ᗮ
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  refine ⟨⟨_,f.toMatrix_mem_unitaryGroup b b⟩,?_⟩
  have a := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap (toLp 2 x)
  have e : f.toLinearEquiv.toLinearMap (toLp 2 x) = toLp 2 y := Submodule.reflection_sub h
  rw [e] at a
  have rep (z : Vec m) : ⇑(b.toBasis.repr (toLp 2 z)) = z := by
    funext j
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  rw [rep,rep] at a
  exact a

lemma right (mu : Measure (Rot m)) [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu] :
    Measure.IsMulRightInvariant mu := by
  have hi : mu.inv = mu := by
    ext s hs
    have a : MeasurableSet ((fun z : Rot m × Rot m => z.1 * z.2) ⁻¹' s) :=
      measurable_mul hs
    have h := (Measure.prod_apply (μ:=mu.inv) (ν:=mu) a).symm.trans (Measure.prod_apply_symm a)
    change (∫⁻ u, mu ((fun v => u*v) ⁻¹' s) ∂mu.inv) =
      ∫⁻ v, mu.inv ((fun u => u*v) ⁻¹' s) ∂mu at h
    simp only [measure_preimage_mul,measure_preimage_mul_right,lintegral_const,measure_univ,mul_one] at h
    have q : mu.inv Set.univ = 1 := by rw [Measure.inv_apply,Set.inv_univ,measure_univ]
    simpa [q] using h.symm
  rw [← hi]
  infer_instance

lemma actCont : Continuous (fun z : Rot m × Vec m => act z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

lemma transfer (mu : Measure (Rot m)) [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (x : Vec m) (hx : x ≠ 0) (s : Set (Vec m)) (hs : MeasurableSet s)
    (cone : ∀ z ∈ s, ∀ c : ℝ, c • z ∈ s) :
    mu {U | act U x ∈ s} ≤ law m s := by
  letI := right mu
  let e := {z : Rot m × Vec m | act z.1 z.2 ∈ s}
  have he : MeasurableSet e := actCont.measurable hs
  have a : mu.prod (law m) e = law m s := by
    rw [Measure.prod_apply he]
    have q (U : Rot m) : law m (Prod.mk U ⁻¹' e) = law m s := by
      change law m (act U ⁻¹' s) = _
      have cm : Continuous (act U) := continuous_const.matrix_mulVec continuous_id
      exact (Measure.map_apply cm.measurable hs).symm.trans (congrArg (fun ν => ν s) (lawInv U))
    simp_rw [q]
    simp
  rw [← a,Measure.prod_apply_symm he]
  calc
    _ = ∫⁻ _ : Vec m, mu {U | act U x ∈ s} ∂law m := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      let c := ‖toLp 2 y‖ / ‖toLp 2 x‖
      have xn : ‖toLp 2 x‖ ≠ 0 := by
        apply norm_ne_zero_iff.mpr
        intro h
        apply hx
        exact congrArg ofLp h
      have h : ‖toLp 2 (c • x)‖ = ‖toLp 2 y‖ := by
        change ‖c • toLp 2 x‖ = _
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ c by unfold c; positivity)]
        exact div_mul_cancel₀ _ xn
      obtain ⟨V,hv⟩ := transit _ _ h
      rw [← measure_preimage_mul_right mu V {U | act U x ∈ s}]
      apply measure_mono
      intro U hu
      change act (U*V) x ∈ s at hu
      change act U y ∈ s
      rw [← hv]
      have eq : act U (act V (c • x)) = c • act (U*V) x := by
        unfold act
        rw [mulVec_mulVec,mulVec_smul]
        rfl
      rw [eq]
      exact cone _ hu c

def headE (k : ℕ) (x : Vec m) := energy (firstCoordinates k x)
def tilt (k : ℕ) (u : ℝ) (i : Fin m) :=
  if i.val < k then u / (2*(1+u)) else -u / (2*(1-u))
def score (k : ℕ) (u : ℝ) (x : Vec m) := ∑ i, tilt k u i * (x i)^2
lemma scoreEq (k : ℕ) (u : ℝ) (x : Vec m) (hu : u^2 < 1) :
    score k u x = u*(2*headE k x - (1+u)*energy x) / (2*(1-u^2)) := by
  have a : 0 < 1+u := by nlinarith [sq_nonneg (1+u)]
  have b : 0 < 1-u := by nlinarith [sq_nonneg (1-u)]
  have c : 0 < 1-u^2 := by linarith
  unfold score headE energy firstCoordinates
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold tilt
  split <;> field_simp <;> ring

lemma scoreInt (n m : ℕ) (hm : m = n + n) (u : ℝ) (hu : u^2 < 1) :
    (∫ x, exp (score (n) u x) ∂law m) = exp (((n:ℝ)/2) * log (1-u^2)) := by
  have a : 0 < 1+u := by nlinarith [sq_nonneg (1+u)]
  have b : 0 < 1-u := by nlinarith [sq_nonneg (1-u)]
  have ha : 1-2*(u/(2*(1+u))) = (1+u)⁻¹ := by field_simp; ring
  have hb : 1-2*(-u/(2*(1-u))) = (1-u)⁻¹ := by field_simp; ring
  have ht (i : Fin m) : 0 < 1-2*tilt (n) u i := by
    unfold tilt
    split
    · rw [ha]; positivity
    · rw [hb]; positivity
  simp only [score,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i : Fin m => fun z : ℝ => exp (tilt (n) u i * z^2))]
  simp_rw [oneSquare _ (ht _)]
  rw [← Real.exp_sum]
  congr 1
  subst m
  rw [Fin.sum_univ_add]
  have l (i : Fin (n)) : tilt (n) u (Fin.castAdd (n) i) = u/(2*(1+u)) :=
    if_pos i.isLt
  have r (i : Fin (n)) : tilt (n) u (Fin.natAdd (n) i) = -u/(2*(1-u)) :=
    if_neg (by simp)
  simp only [l,r,ha,hb,log_inv,neg_neg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show 1-u^2 = (1+u)*(1-u) by ring,Real.log_mul a.ne' b.ne']
  try push_cast
  ring

lemma bad (n : ℕ) (u : ℝ) (hu : u^2 < 1) :
    law (2*n) {z | 0 ≤ u*(2*headE (n) z - (1+u)*energy z)} ≤
      ENNReal.ofReal (exp (-((n:ℝ)/2) * u^2)) := by
  let f := fun z : Vec (2*n) => exp (score (n) u z)
  have hi : Integrable f (law (2*n)) := by
    by_contra h
    exact (exp_pos _).ne' ((scoreInt n (2*n) (by omega) u hu).symm.trans (integral_undef h))
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => (exp_pos (score (n) u z)).le) hi 1
  rw [one_mul,scoreInt n _ (by omega) u hu] at h
  have sub : {z : Vec (2*n) | 0 ≤ u*(2*headE (n) z - (1+u)*energy z)} ⊆ {z | 1 ≤ f z} := by
    intro z hz
    apply Real.one_le_exp
    rw [scoreEq _ _ _ hu]
    exact div_nonneg hz (by linarith)
  refine (measure_mono sub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law (2*n)) {z | 1 ≤ f z})]
  apply ENNReal.ofReal_le_ofReal
  apply h.trans
  rw [Real.exp_le_exp]
  have e := Real.log_le_sub_one_of_pos (show 0 < 1-u^2 by linarith)
  linarith [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ (n:ℝ)/2 by positivity)]

lemma contE : Continuous (energy (n:=m)) := by unfold energy; fun_prop
lemma contH (k : ℕ) : Continuous (headE (m:=m) k) := by
  apply contE.comp
  apply continuous_pi
  intro i
  unfold firstCoordinates
  split
  · exact continuous_apply i
  · exact continuous_const
lemma scaleE (c : ℝ) (z : Vec m) : energy (c • z) = c^2 * energy z := by
  simp [energy,Pi.smul_apply,mul_pow,Finset.mul_sum]
lemma scaleH (k : ℕ) (c : ℝ) (z : Vec m) : headE k (c • z) = c^2 * headE k z := by
  have e : firstCoordinates k (c • z) = c • firstCoordinates k z := by
    ext i
    simp [firstCoordinates,mul_ite]
  unfold headE
  rw [e,scaleE]
lemma projE (U : Rot m) (k : ℕ) (X : Vec m) :
    vectorSquare (halfProjection U k X) = headE k (act U X) := by
  unfold headE
  rw [energyV]
  exact isoV (star U) _
lemma onCone (n : ℕ) (mu : Measure (Rot (2*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (X : Vec (2*n)) (hX : X ≠ 0) (u : ℝ) (hu : u^2 < 1) :
    mu {U | 0 ≤ u*(2*vectorSquare (halfProjection U (n) X) - (1+u)*vectorSquare X)} ≤
      ENNReal.ofReal (exp (-((n:ℝ)/2) * u^2)) := by
  let s := {z : Vec (2*n) | 0 ≤ u*(2*headE (n) z - (1+u)*energy z)}
  have ms : MeasurableSet s :=
    measurableSet_le measurable_const (measurable_const.mul
      ((measurable_const.mul (contH _).measurable).sub (measurable_const.mul contE.measurable)))
  have h : ∀ z ∈ s, ∀ c : ℝ, c • z ∈ s := by
    intro z hz c
    change 0 ≤ u*(2*headE (n) z - (1+u)*energy z) at hz
    change 0 ≤ u*(2*headE (n) (c • z) - (1+u)*energy (c • z))
    rw [scaleH,scaleE]
    linarith only [mul_nonneg (sq_nonneg c) hz]
  refine le_trans (measure_mono ?_) ((transfer mu X hX s ms h).trans (bad n u hu))
  intro U hU
  change 0 ≤ u*(2*headE (n) (act U X) - (1+u)*energy (act U X))
  rw [energyV,isoV,← projE]
  exact hU


lemma haarExists [Nonempty (Fin m)] :
    ∃ mu : Measure (Rot m), IsProbabilityMeasure mu ∧ Measure.IsMulLeftInvariant mu := by
  have hc : IsCompact (unitary (Matrix (Fin m) (Fin m) ℝ) : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    refine (isCompact_closedBall (0 : Matrix (Fin m) (Fin m) ℝ) 1).of_isClosed_subset isClosed_unitary ?_
    intro A h
    rw [Metric.mem_closedBall,dist_zero_right,CStarRing.norm_of_mem_unitary h]
  letI : CompactSpace (Rot m) := isCompact_iff_compactSpace.mp hc
  let K : TopologicalSpace.PositiveCompacts (Rot m) := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  exact ⟨Measure.haarMeasure K,⟨Measure.haarMeasure_self (K₀:=K)⟩,inferInstance⟩

abbrev CU (m : ℕ) := Matrix.unitaryGroup (Fin m) ℂ
abbrev CV (m : ℕ) := Fin m → ℂ
def actC (U : CU m) (x : CV m) := (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ x
lemma selfC (x : CV m) : (star x ⬝ᵥ x).re = vectorSquare x := by
  simp [dotProduct, Complex.re_sum,Complex.mul_re,vectorSquare,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
lemma isoC (U : CU m) (x : CV m) : vectorSquare (actC U x) = vectorSquare x := by
  have h : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * U.val = 1 := U.property.1
  rw [← selfC,← selfC x]
  unfold actC
  rw [Matrix.star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]
lemma projC (U : CU m) (k : ℕ) (X : CV m) :
    vectorSquare (halfProjection U k X) = vectorSquare (firstCoordinates k (actC U X)) :=
  isoC (star U) _
def embed (O : Rot m) : CU m :=
  ⟨(O : Matrix (Fin m) (Fin m) ℝ).map Complex.ofRealHom,by
    have a : O.valᴴ * O.val = 1 := O.property.1
    have b : O.val * O.valᴴ = 1 := O.property.2
    have h : Function.Semiconj Complex.ofRealHom star star := by intro x; simp
    constructor
    · rw [Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_map _ h,← Matrix.map_mul,a,Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [Matrix.star_eq_conjTranspose,← Matrix.conjTranspose_map _ h,← Matrix.map_mul,b,Matrix.map_one _ (map_zero _) (map_one _)]⟩
def reV (x : CV m) : Vec m := fun i => (x i).re
def imV (x : CV m) : Vec m := fun i => (x i).im
lemma parts (x : CV m) : vectorSquare x = energy (reV x) + energy (imV x) := by
  simp only [reV,imV,vectorSquare,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,energy,Finset.sum_add_distrib]
  simp only [pow_two]
lemma rotParts (k : ℕ) (O : Rot m) (x : CV m) :
    vectorSquare (firstCoordinates k (actC (embed O) x)) =
      headE k (act O (reV x)) + headE k (act O (imV x)) := by
  rw [parts]
  congr 2 <;> funext i <;> simp [reV,imV,actC,act,embed,firstCoordinates,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.im_sum] <;> split <;> simp [Complex.re_sum,Complex.im_sum]
lemma ce : Continuous (embed (m:=m)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun a : Rot m => ((a.val i j : ℝ) : ℂ))
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

def badR (n : ℕ) (x : Vec (2*n)) (t : ℝ) : Set (Rot (2*n)) :=
  {O | 0 < t*(2*headE n (act O x) - (1+t)*energy x)}
lemma strictBound (n : ℕ) (ν : Measure (Rot (2*n))) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (x : Vec (2*n)) (t : ℝ) :
    ν (badR n x t) ≤ ENNReal.ofReal (exp (-((n:ℝ)/2)*t^2)) := by
  by_cases hx : x = 0
  · subst x
    simp [badR,headE,energy,act,firstCoordinates]
  by_cases ht : t^2 < 1
  · refine le_trans (measure_mono ?_) (onCone n ν x hx t ht)
    intro O hO
    change 0 < t*(2*headE n (act O x) - (1+t)*energy x) at hO
    rw [energyV,← projE] at hO
    exact hO.le
  suffices e : badR n x t = ∅ by simp [e]
  apply Set.eq_empty_of_forall_notMem
  intro O h
  change 0 < t*(2*headE n (act O x) - (1+t)*energy x) at h
  have lo : 0 ≤ headE n (act O x) := by unfold headE energy; positivity
  have hi : headE n (act O x) ≤ energy x := by
    conv_rhs => rw [energyV,← isoV O,← energyV]
    unfold headE energy
    apply Finset.sum_le_sum
    intro i _
    unfold firstCoordinates
    split
    · exact le_rfl
    · simpa using sq_nonneg (act O x i)
  rcases le_total 0 t with hp | hp
  · have h1 : 1 ≤ t := by nlinarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp
      (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (lo.trans hi)] :
        2*headE n (act O x) - (1+t)*energy x ≤ 0))) h
  · have h1 : t ≤ -1 := by nlinarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hp
      (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1+t ≤ 0 by linarith) (lo.trans hi)] :
        0 ≤ 2*headE n (act O x) - (1+t)*energy x))) h

lemma pairBound (n : ℕ) (ν : Measure (Rot (2*n))) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (x : CV (2*n)) (t : ℝ) :
    ν {O | 0 < t*(2*vectorSquare (firstCoordinates n (actC (embed O) x)) - (1+t)*vectorSquare x)}
      ≤ ENNReal.ofReal (2*exp (-((n:ℝ)/2)*t^2)) := by
  rw [two_mul (exp _),ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (strictBound n ν (reV x) t) (strictBound n ν (imV x) t)))
  intro O h
  simp only [Set.mem_setOf_eq,rotParts,parts x] at h
  simp only [badR,Set.mem_union,Set.mem_setOf_eq]
  by_contra! e
  linarith only [e.1,e.2,h]

lemma complexBound (n : ℕ) (hn : 0 < n) (mu : Measure (CU (2*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (x : CV (2*n)) (t : ℝ) :
    mu {U | 0 < t*(2*vectorSquare (firstCoordinates n (actC U x)) - (1+t)*vectorSquare x)}
      ≤ ENNReal.ofReal (2*exp (-((n:ℝ)/2)*t^2)) := by
  letI : Nonempty (Fin (2*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨ν,hν,hν'⟩ := haarExists (m:=2*n)
  let S := {U : CU (2*n) | 0 < t*(2*vectorSquare (firstCoordinates n (actC U x)) - (1+t)*vectorSquare x)}
  have a : Continuous (fun U : CU (2*n) => actC U x) := continuous_subtype_val.matrix_mulVec continuous_const
  have b : Continuous (fun y : CV (2*n) => firstCoordinates n y) := by
    apply continuous_pi
    intro i
    unfold firstCoordinates
    split
    · exact continuous_apply i
    · exact continuous_const
  have c : Continuous (fun y : CV (2*n) => vectorSquare y) := by unfold vectorSquare; fun_prop
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_const.mul ((measurable_const.mul (c.comp (b.comp a)).measurable).sub measurable_const))
  let e := {z : Rot (2*n) × CU (2*n) | embed z.1 * z.2 ∈ S}
  have he : MeasurableSet e := ((ce.comp continuous_fst).mul continuous_snd).measurable hs
  have eq (O : Rot (2*n)) : mu (Prod.mk O ⁻¹' e) = mu S :=
    measure_preimage_mul mu (embed O) S
  have d : ν.prod mu e = mu S := by
    rw [Measure.prod_apply he]
    simp_rw [eq]
    simp
  change mu S ≤ _
  rw [← d,Measure.prod_apply_symm he]
  refine le_trans (lintegral_mono (g:=fun _ => ENNReal.ofReal (2*exp (-((n:ℝ)/2)*t^2))) ?_) (by simp)
  intro U
  refine le_trans (measure_mono ?_) (pairBound n ν (actC U x) t)
  intro O h
  change 0 < t*(2*vectorSquare (firstCoordinates n (actC (embed O * U) x)) - (1+t)*vectorSquare x) at h
  simp only [Set.mem_setOf_eq,isoC]
  unfold actC at *
  rw [mulVec_mulVec]
  exact h

end ChiProof
open WithLp ChiProof QAlgorithms.Papers.Independent.Intake100.P61
set_option maxHeartbeats 800000

theorem solution
    (n : ℕ) (hn : 0 < n) (X : Fin (2 * n) → ℂ) (hX : X ≠ 0)
    (mu : Measure (Matrix.unitaryGroup (Fin (2 * n)) ℂ))
    [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (epsilon : ℝ) (heps : 0 < epsilon) (heps1 : epsilon ≤ 1)
    (hregime : 2 * Real.exp (-(n : ℝ) / 2) ≤ epsilon) :
    mu {U | 2 * vectorSquare (halfProjection U n X) ≥
      (1 + 1.5 * Real.sqrt (Real.log (2 / epsilon) / n)) * vectorSquare X} ≤
        ENNReal.ofReal epsilon ∧
    mu {U | 2 * vectorSquare (halfProjection U n X) ≤
      (1 - 2.2 * Real.sqrt (Real.log (2 / epsilon) / n)) * vectorSquare X} ≤
        ENNReal.ofReal epsilon := by
  have h0 : toLp 2 X ≠ 0 := fun e => hX (congrArg ofLp e)
  have hp : 0 < vectorSquare X := by
    have b := sq_pos_of_pos (norm_pos_iff.mpr h0)
    rw [EuclideanSpace.norm_sq_eq] at b
    exact b
  let r := √(log (2 / epsilon) / n)
  let u := √2 * r
  have hlog : 0 < log (2 / epsilon) :=
    log_pos ((lt_div_iff₀ heps).mpr (by linarith))
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 < u := by unfold u; positivity
  have hs : √2 < (1.5 : ℝ) := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hu1 : u < 1.5 * r := mul_lt_mul_of_pos_right hs hr
  have hu2 : u < 2.2 * r := by linarith
  have eq : 2 * exp (-((n:ℝ)/2)*u^2) = epsilon := by
    unfold u r
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
      show -((n:ℝ)/2)*(2*(log (2 / epsilon) / n)) = - log (2 / epsilon) by field_simp,
      Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  have upper := complexBound n hn mu X u
  have lower := complexBound n hn mu X (-u)
  rw [eq] at upper
  rw [neg_sq,eq] at lower
  constructor
  · refine (measure_mono ?_).trans upper
    intro U h
    simp only [Set.mem_setOf_eq,projC] at h ⊢
    exact mul_pos hu (by linarith only [h,mul_lt_mul_of_pos_right hu1 hp])
  · refine (measure_mono ?_).trans lower
    intro U h
    simp only [Set.mem_setOf_eq,projC] at h ⊢
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hu)
      (by linarith only [h,mul_lt_mul_of_pos_right hu2 hp])

end
