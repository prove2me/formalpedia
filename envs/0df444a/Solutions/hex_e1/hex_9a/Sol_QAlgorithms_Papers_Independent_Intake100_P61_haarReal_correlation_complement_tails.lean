-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P61.haarReal_correlation_complement_tails
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T20:22:33.822483+00:00
-- url     : https://prove2.me/submissions/8bfbf076-2429-4099-a0c8-7b72df65338a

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

lemma scoreInt (n m : ℕ) (hm : m = 2*n + 2*n) (u : ℝ) (hu : u^2 < 1) :
    (∫ x, exp (score (2*n) u x) ∂law m) = exp (n * log (1-u^2)) := by
  have a : 0 < 1+u := by nlinarith [sq_nonneg (1+u)]
  have b : 0 < 1-u := by nlinarith [sq_nonneg (1-u)]
  have ha : 1-2*(u/(2*(1+u))) = (1+u)⁻¹ := by field_simp; ring
  have hb : 1-2*(-u/(2*(1-u))) = (1-u)⁻¹ := by field_simp; ring
  have ht (i : Fin m) : 0 < 1-2*tilt (2*n) u i := by
    unfold tilt
    split
    · rw [ha]; positivity
    · rw [hb]; positivity
  simp only [score,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i : Fin m => fun z : ℝ => exp (tilt (2*n) u i * z^2))]
  simp_rw [oneSquare _ (ht _)]
  rw [← Real.exp_sum]
  congr 1
  subst m
  rw [Fin.sum_univ_add]
  have l (i : Fin (2*n)) : tilt (2*n) u (Fin.castAdd (2*n) i) = u/(2*(1+u)) :=
    if_pos i.isLt
  have r (i : Fin (2*n)) : tilt (2*n) u (Fin.natAdd (2*n) i) = -u/(2*(1-u)) :=
    if_neg (by simp)
  simp only [l,r,ha,hb,log_inv,neg_neg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show 1-u^2 = (1+u)*(1-u) by ring,Real.log_mul a.ne' b.ne']
  push_cast
  ring

lemma bad (n : ℕ) (u : ℝ) (hu : u^2 < 1) :
    law (4*n) {z | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)} ≤
      ENNReal.ofReal (exp (-(n:ℝ) * u^2)) := by
  let f := fun z : Vec (4*n) => exp (score (2*n) u z)
  have hi : Integrable f (law (4*n)) := by
    by_contra h
    exact (exp_pos _).ne' ((scoreInt n (4*n) (by omega) u hu).symm.trans (integral_undef h))
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => (exp_pos (score (2*n) u z)).le) hi 1
  rw [one_mul,scoreInt n _ (by omega) u hu] at h
  have sub : {z : Vec (4*n) | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)} ⊆ {z | 1 ≤ f z} := by
    intro z hz
    apply Real.one_le_exp
    rw [scoreEq _ _ _ hu]
    exact div_nonneg hz (by linarith)
  refine (measure_mono sub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law (4*n)) {z | 1 ≤ f z})]
  apply ENNReal.ofReal_le_ofReal
  apply h.trans
  rw [Real.exp_le_exp]
  have e := Real.log_le_sub_one_of_pos (show 0 < 1-u^2 by linarith)
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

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
lemma onCone (n : ℕ) (mu : Measure (Rot (4*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (X : Vec (4*n)) (hX : X ≠ 0) (u : ℝ) (hu : u^2 < 1) :
    mu {U | 0 ≤ u*(2*vectorSquare (halfProjection U (2*n) X) - (1+u)*vectorSquare X)} ≤
      ENNReal.ofReal (exp (-(n:ℝ) * u^2)) := by
  let s := {z : Vec (4*n) | 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z)}
  have ms : MeasurableSet s :=
    measurableSet_le measurable_const (measurable_const.mul
      ((measurable_const.mul (contH _).measurable).sub (measurable_const.mul contE.measurable)))
  have h : ∀ z ∈ s, ∀ c : ℝ, c • z ∈ s := by
    intro z hz c
    change 0 ≤ u*(2*headE (2*n) z - (1+u)*energy z) at hz
    change 0 ≤ u*(2*headE (2*n) (c • z) - (1+u)*energy (c • z))
    rw [scaleH,scaleE]
    linarith only [mul_nonneg (sq_nonneg c) hz]
  refine le_trans (measure_mono ?_) ((transfer mu X hX s ms h).trans (bad n u hu))
  intro U hU
  change 0 ≤ u*(2*headE (2*n) (act U X) - (1+u)*energy (act U X))
  rw [energyV,isoV,← projE]
  exact hU

def dev (n : ℕ) (X : Vec (4*n)) (r : ℝ) :=
  {U : Rot (4*n) | r * vectorSquare X <
    |2 * vectorSquare (halfProjection U (2*n) X) - vectorSquare X|}

lemma devBound (n : ℕ) (mu : Measure (Rot (4*n))) [IsProbabilityMeasure mu]
    [Measure.IsMulLeftInvariant mu] (X : Vec (4*n)) (r : ℝ) (hr : 0 ≤ r) (hu : r^2 < 1) :
    mu (dev n X r) ≤ ENNReal.ofReal (2 * exp (-(n:ℝ) * r^2)) := by
  by_cases h : X = 0
  · have e : dev n X r = ∅ := by
      subst X
      ext U
      have hz : firstCoordinates (2*n) (0 : Vec (4*n)) = 0 := by ext; simp [firstCoordinates]
      simp [dev,halfProjection,hz,vectorSquare]
    rw [e,measure_empty]; exact bot_le
  have a := onCone n mu X h r hu
  have b := onCone n mu X h (-r) (by rwa [neg_sq])
  rw [neg_sq] at b
  rw [two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add a b))
  intro U he
  change r * vectorSquare X < |2 * vectorSquare (halfProjection U (2*n) X) - vectorSquare X| at he
  simp only [Set.mem_union,Set.mem_setOf_eq]
  rcases lt_abs.mp he with h1|h1
  · left; exact mul_nonneg hr (by linarith)
  · right; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

lemma polar (X Y : Vec m) :
    vectorSquare (X+Y) - vectorSquare (X-Y) = 4 * realDot X Y ∧
    vectorSquare (X+Y) + vectorSquare (X-Y) = 2 * (vectorSquare X + vectorSquare Y) := by
  simp only [vectorSquare,realDot,Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  constructor
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma splits (U : Rot m) (k : ℕ) (X Y : Vec m) :
    halfProjection U k (X+Y) = halfProjection U k X + halfProjection U k Y ∧
    halfProjection U k (X-Y) = halfProjection U k X - halfProjection U k Y := by
  have a (x y : Vec m) : firstCoordinates k (x+y) = firstCoordinates k x + firstCoordinates k y := by
    ext i; simp [firstCoordinates]; split <;> simp
  have b (x y : Vec m) : firstCoordinates k (x-y) = firstCoordinates k x - firstCoordinates k y := by
    ext i; simp [firstCoordinates]; split <;> simp
  simp only [halfProjection,mulVec_add,mulVec_sub,a,b,and_self]

def err (n : ℕ) (X Y : Vec (4*n)) (r : ℝ) := dev n (X+Y) r ∪ dev n (X-Y) r
lemma errProb (n : ℕ) (hn : 0 < n) (X Y : Vec (4*n)) (mu : Measure (Rot (4*n)))
    [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (x : ℝ) (hx : 0 ≤ x) (hxmax : x ≤ (n:ℝ)/2) :
    mu (err n X Y (√(x/n))) ≤ ENNReal.ofReal (4 * exp (-x)) := by
  have h : (0:ℝ) < n := by positivity
  have a := Real.sq_sqrt (show 0 ≤ x / n by positivity)
  have b : (√(x/n))^2 < 1 := by rw [a,div_lt_iff₀ h]; linarith
  refine (measure_union_le _ _).trans ((add_le_add (devBound n mu (X+Y) _ (sqrt_nonneg _) b)
    (devBound n mu (X-Y) _ (sqrt_nonneg _) b)).trans_eq ?_)
  rw [a,neg_mul,mul_div_cancel₀ _ h.ne',← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma good (n : ℕ) (X Y : Vec (4*n)) (r : ℝ) (U : Rot (4*n)) (h : U ∉ err n X Y r) :
    |2*realDot (halfProjection U (2*n) X) (halfProjection U (2*n) Y) - realDot X Y| ≤
      r * (vectorSquare X + vectorSquare Y) / 2 := by
  have a := polar X Y
  have b := polar (halfProjection U (2*n) X) (halfProjection U (2*n) Y)
  simp only [err,dev,Set.mem_union,Set.mem_setOf_eq,not_or,not_lt,abs_le,
    (splits U (2*n) X Y).1,(splits U (2*n) X Y).2] at h
  rw [abs_le]
  constructor <;> linarith only [h.1.1,h.1.2,h.2.1,h.2.2,a.1,b.1,congrArg (fun z : ℝ => r*z) a.2]

lemma complement (U : Rot m) (k : ℕ) (X Y : Vec m) :
    realDot (X - halfProjection U k X) (Y - halfProjection U k Y) =
      realDot X Y - realDot (halfProjection U k X) (halfProjection U k Y) := by
  have e (x : Vec m) : act U (halfProjection U k x) = firstCoordinates k (act U x) := by
    unfold act halfProjection
    rw [mulVec_mulVec,U.property.2,one_mulVec]
  have a (x y : Vec m) : act U (x-y) = act U x - act U y := mulVec_sub _ _ _
  rw [← isoDot U (X-_) (Y-_),← isoDot U X Y,← isoDot U (halfProjection _ _ _) (halfProjection _ _ _),
    a,a,e,e]
  unfold realDot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,firstCoordinates]
  split <;> simp

lemma eight (x : ℝ) : ENNReal.ofReal (4*exp (-x)) ≤ ENNReal.ofReal (8*exp (-x)) :=
  ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-x)])

end ChiProof
open ChiProof QAlgorithms.Papers.Independent.Intake100.P61

theorem solution
    (n : ℕ) (hn : 0 < n) (X Y : Fin (4 * n) → ℝ)
    (hXY : 0 < vectorSquare X + vectorSquare Y)
    (mu : Measure (Matrix.unitaryGroup (Fin (4 * n)) ℝ))
    [IsProbabilityMeasure mu] [Measure.IsMulLeftInvariant mu]
    (x : ℝ) (hx : 0 ≤ x) (hxmax : x ≤ (n : ℝ) / 2) :
    mu {U | realDot (halfProjection U (2 * n) X) (halfProjection U (2 * n) Y) ≤
      (1 / 2 : ℝ) * realDot X Y - Real.sqrt (x / n) *
        (vectorSquare X + vectorSquare Y)} ≤ ENNReal.ofReal (4 * Real.exp (-x)) ∧
    mu {U | |realDot (halfProjection U (2 * n) X) (halfProjection U (2 * n) Y) -
      realDot (X - halfProjection U (2 * n) X) (Y - halfProjection U (2 * n) Y)| ≥
        2 * Real.sqrt (x / n) * (vectorSquare X + vectorSquare Y)} ≤
      ENNReal.ofReal (8 * Real.exp (-x)) := by
  by_cases hx0 : x = 0
  · subst x
    constructor <;> refine (measure_mono (Set.subset_univ _)).trans ?_ <;>
      rw [measure_univ] <;> norm_num
  let r := √(x / n)
  have h : 0 < r * (vectorSquare X + vectorSquare Y) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) (by positivity))) hXY
  have q := errProb n hn X Y mu x hx hxmax
  constructor
  · refine (measure_mono ?_).trans q
    intro U hu
    by_contra he
    have a := (abs_le.mp (good n X Y r U he)).1
    simp only [Set.mem_setOf_eq] at hu
    change _ ≤ 1 / 2 * realDot X Y - r * (vectorSquare X + vectorSquare Y) at hu
    linarith
  · refine (measure_mono ?_).trans (q.trans (eight x))
    intro U hu
    by_contra he
    have a := good n X Y r U he
    simp only [Set.mem_setOf_eq,complement] at hu
    rw [show ∀ w z : ℝ, w - (z-w) = 2*w-z from fun w z => by ring] at hu
    change 2*r*(vectorSquare X+vectorSquare Y) ≤ _ at hu
    linarith

end
