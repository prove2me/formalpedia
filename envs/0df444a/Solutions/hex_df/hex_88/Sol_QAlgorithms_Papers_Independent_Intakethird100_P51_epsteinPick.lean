-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.epsteinPick
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:41:00.01953+00:00
-- url     : https://prove2.me/submissions/a0650724-1e62-4494-9ef8-fd6e30432c65

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Topology Real
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open Filter MeasureTheory Module
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
namespace UpperCalc
variable {A : Type} [Fintype A] [DecidableEq A]

def upper : Set ℂ := {z : ℂ | 0 < z.im}
lemma uopen : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

def ray (v : A → ℂ) : Mat A →ₗ[ℂ] ℂ where
  toFun X := star v ⬝ᵥ (X *ᵥ v)
  map_add' X Y := by simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' a X := by simp [Matrix.smul_mulVec,dotProduct_smul]

def Strict (X : Mat A) := ∀ v : A → ℂ, v ≠ 0 → 0 < (ray v X).im

lemma herm_im {X : Mat A} (h : X.IsHermitian) (v : A → ℂ) : (ray v X).im = 0 := by
  have e : star (ray v X) = ray v X := by
    change star (star v ⬝ᵥ (X *ᵥ v)) = _
    rw [star_dotProduct,star_star,star_mulVec,h.eq,← Matrix.dotProduct_mulVec]
    rfl
  have a := congrArg Complex.im e
  simp only [Complex.star_def,Complex.conj_im] at a
  linarith

lemma ray_pos {X : Mat A} (h : X.PosDef) {v : A → ℂ} (hv : v ≠ 0) :
    0 < (ray v X).re :=
  (Complex.pos_iff.mp (h.dotProduct_mulVec_pos hv)).1

lemma pencil {R B : Mat A} (hr : R.PosDef) (hb : B.IsHermitian) {z : ℂ} (hz : z ∈ upper) :
    Strict (z • R + B) := by
  intro v hv
  rw [map_add,map_smul,smul_eq_mul,Complex.add_im,Complex.mul_im,herm_im hb,
    herm_im hr.1,mul_zero,zero_add,add_zero]
  exact mul_pos hz (ray_pos hr hv)

lemma eig {X : Mat A} {z : ℂ} (hz : z ∈ spectrum ℂ X) :
    ∃ v : A → ℂ, v ≠ 0 ∧ X *ᵥ v = z • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  exact ⟨v,hv.2,hv.apply_eq_smul⟩

lemma ray_eig {X : Mat A} {z : ℂ} {v : A → ℂ} (h : X *ᵥ v = z • v) :
    (ray v X).im = z.im * (ray v 1).re := by
  have e : ray v X = z * ray v 1 := by
    change star v ⬝ᵥ (X *ᵥ v) = z * (star v ⬝ᵥ ((1 : Mat A) *ᵥ v))
    rw [h,dotProduct_smul,Matrix.one_mulVec,smul_eq_mul]
  rw [e,Complex.mul_im,herm_im Matrix.isHermitian_one,mul_zero,zero_add]

lemma upper_spec {X : Mat A} (h : Strict X) : spectrum ℂ X ⊆ upper := by
  intro z hz
  obtain ⟨v,hv,e⟩ := eig hz
  have a := h v hv
  rw [ray_eig e] at a
  exact pos_of_mul_pos_left a (ray_pos PosDef.one hv).le

lemma contour [Nonempty A] {X : Mat A} (h : Strict X) :
    ∃ cr : ℂ × ℝ, UpperLogContour X cr.1 cr.2 := by
  have fin := X.finite_spectrum (R := ℂ)
  have ne := spectrum.nonempty X
  obtain ⟨b,hb⟩ := (fin.image (fun z : ℂ => Complex.normSq z / (2*z.im))).bddAbove
  let t := max b 0 + 1
  have ht : 0 < t := by unfold t; linarith [le_max_right b 0]
  let c := (t : ℂ) * Complex.I
  have inner (z) (hz : z ∈ spectrum ℂ X) : dist z c < t := by
    have ip : 0 < z.im := upper_spec h hz
    have bound : Complex.normSq z / (2*z.im) < t :=
      lt_of_le_of_lt (hb (Set.mem_image_of_mem _ hz))
        (by unfold t; linarith [le_max_left b 0])
    rw [div_lt_iff₀ (by positivity)] at bound
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) ht.le,Complex.sq_norm, Complex.normSq_sub]
    simp [c,Complex.normSq_mul,Complex.normSq_ofReal]
    nlinarith
  obtain ⟨z,hz,m⟩ := fin.isCompact.exists_isMaxOn ne (f := fun z => dist z c) (continuous_id.dist continuous_const).continuousOn
  refine ⟨(c,(dist z c + t)/2), by dsimp; positivity,?_,?_⟩
  · simp [c]; linarith [inner z hz]
  intro y hy
  rw [Metric.mem_ball]
  dsimp
  linarith [show dist y c ≤ dist z c from m hy,inner z hz]

lemma inv_diff {Y : Mat A} (h : IsUnit Y) : DifferentiableAt ℂ (fun Z : Mat A => Z⁻¹) Y := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (hasFDerivAt_ringInverse (𝕜 := ℂ) h.unit).differentiableAt

lemma inv_cont {Y : Mat A} (h : IsUnit Y) : ContinuousAt (fun Z : Mat A => Z⁻¹) Y :=
  (inv_diff h).continuousAt

lemma holo_int {f g : ℂ → ℝ → Mat A}
    (hf : ContinuousOn (Function.uncurry f) (upper ×ˢ Set.Icc 0 1))
    (hg : ContinuousOn (Function.uncurry g) (upper ×ˢ Set.Icc 0 1))
    (hd : ∀ z ∈ upper, ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun z => f z t) (g z t) z) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ in (0:ℝ)..1, f z t) upper := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp uopen z hz
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (uopen.mem_nhds hz)
  have ht : Set.Ioc (0:ℝ) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
  have cm := (isCompact_closedBall z s).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := cm.exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono_left hsub))
  have cont {k : ℂ → ℝ → Mat A} (h : ContinuousOn (Function.uncurry k) (upper ×ˢ Set.Icc 0 1))
      {w : ℂ} (hw : w ∈ upper) : IntegrableOn (k w) (Set.Ioc 0 1) volume := by
    have t : ContinuousOn (k w) (Set.Icc 0 1) :=
      h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hw,h⟩)
    exact (t.integrableOn_Icc).mono_set ht
  have m : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) 1), t ∈ Set.Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ht h
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds z hs) ?_ (cont hf hz)
    (cont hg hz).aestronglyMeasurable ?_ (integrableOn_const (by simp)) ?_).2.differentiableAt.differentiableWithinAt
  · exact Filter.eventually_of_mem (uopen.mem_nhds hz) fun w hw => (cont hf hw).aestronglyMeasurable
  · exact m.mono fun t ht w hw => hC (w,t) ⟨hw,ht⟩
  exact m.mono fun t ht w hw => hd w (hsub hw) t ht

def subX (X : Mat A) (z : ℂ) := z • (1 : Mat A) - X

lemma sub_unit {X : Mat A} {z : ℂ} (hz : z ∉ spectrum ℂ X) : IsUnit (subX X z) := by
  simpa only [spectrum.mem_iff,not_not,Algebra.algebraMap_eq_smul_one,subX] using hz

lemma detu {X : Mat A} (h : IsUnit X) : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp h

lemma invcircle {X : Mat A} {c : ℂ} {r : ℝ} (h : UpperLogContour X c r) :
    circleIntegral (fun z => (subX X z)⁻¹) c r = (2 * (π : ℂ) * Complex.I) • (1 : Mat A) := by
  have hr := h.1
  let Y := X - c • (1 : Mat A)
  let D := fun w : ℂ => 1 - w • Y
  let F := fun w => (D w)⁻¹
  have eq (w : ℂ) (hw : w ≠ 0) : D w = w • subX X (c+w⁻¹) := by
    simp only [D,Y,subX,add_smul,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hw,one_smul]
    abel
  have unit (w : ℂ) (hw : w ∈ Metric.closedBall (0:ℂ) r⁻¹) : IsUnit (D w) := by
    by_cases e : w = 0
    · simp [e,D]
    have z : c + w⁻¹ ∉ spectrum ℂ X := by
      intro hz
      have a := h.2.2 hz
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_inv] at a
      rw [Metric.mem_closedBall,dist_zero_right] at hw
      exact (not_lt.mpr hw) ((inv_lt_comm₀ (norm_pos_iff.mpr e) hr).mp a)
    rw [eq w e,Algebra.smul_def]
    exact (isUnit_iff_ne_zero.mpr e).map (algebraMap ℂ (Mat A)) |>.mul (sub_unit z)
  have diff : DifferentiableOn ℂ F (Metric.closedBall (0:ℂ) r⁻¹) := by
    intro w hw
    exact ((inv_diff (unit w hw)).comp w (show DifferentiableAt ℂ D w by unfold D; fun_prop)).differentiableWithinAt
  have h0 : (0:ℂ) ∈ Metric.ball 0 r⁻¹ := Metric.mem_ball_self (inv_pos.mpr hr)
  have cc := diff.circleIntegral_sub_inv_smul h0
  have f0 : F 0 = 1 := by simp [F,D]
  rw [f0] at cc
  rw [← cc, circleIntegral,circleIntegral]
  let p := fun t : ℝ => deriv (circleMap 0 r⁻¹) t •
    ((circleMap 0 r⁻¹ t - 0)⁻¹ • F (circleMap 0 r⁻¹ t))
  have rev : (∫ t : ℝ in (0:ℝ)..2*π, p (2*π-t)) = ∫ t : ℝ in (0:ℝ)..2*π, p t := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  refine Eq.trans ?_ rev
  apply intervalIntegral.integral_congr
  intro t _
  let w := circleMap 0 r⁻¹ (2*π-t)
  let u := circleMap 0 r t
  have wn : w ≠ 0 := circleMap_ne_center (inv_ne_zero hr.ne')
  have uw : u*w = 1 := by
    simp only [u,w,circleMap_zero,Complex.ofReal_inv,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_ofNat,sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I]
    field_simp
  have zw : circleMap c r t = c + w⁻¹ := by
    have e : u = w⁻¹ := eq_inv_of_mul_eq_one_left uw
    rw [← e,add_comm,← sub_eq_iff_eq_add]
    exact circleMap_sub_center _ _ _
  have du := unit w (Metric.sphere_subset_closedBall
    (circleMap_mem_sphere _ (inv_pos.mpr hr).le _))
  have inv : (subX X (circleMap c r t))⁻¹ = w • F w := by
    have su : IsUnit (subX X (circleMap c r t)) := by
      apply sub_unit
      intro a
      exact (ne_of_lt (Metric.mem_ball.mp (h.2.2 a))) (circleMap_mem_sphere c hr.le t)
    apply su.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ (detu su), Matrix.mul_smul,← Matrix.smul_mul,
      zw,← eq w wn]
    exact (Matrix.mul_nonsing_inv _ (detu du)).symm
  change deriv (circleMap c r) t • (subX X (circleMap c r t))⁻¹ = _
  rw [inv,deriv_circleMap]
  dsimp only [p]
  rw [deriv_circleMap,sub_zero,smul_smul,smul_smul]
  change (u * Complex.I * w) • F w = (w * Complex.I * w⁻¹) • F w
  rw [mul_right_comm,uw,mul_right_comm w, mul_inv_cancel₀ wn]

def path (a : ℝ) (X : Mat A) (t : ℝ) : Mat A :=
  ((1-(t:ℂ))*a) • 1 + (t:ℂ) • X
def line (a : ℝ) (z : ℂ) (t : ℝ) : ℂ := (1-(t:ℂ))*a + t*z
def kern (a : ℝ) (X : Mat A) (t : ℝ) :=
  (X - (a:ℂ) • 1) * (path a X t)⁻¹
def seg (a : ℝ) (X : Mat A) :=
  Complex.log (a:ℂ) • (1 : Mat A) + ∫ t : ℝ in (0:ℝ)..1, kern a X t

lemma line_ne {a t : ℝ} (ha : a ≠ 0) {z : ℂ} (hz : z ∈ upper) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    line a z t ≠ 0 := by
  rcases ht.1.eq_or_lt with h|h
  · simp [line,← h,ha]
  have e : 0 < (line a z t).im := by
    simpa [line,Complex.mul_im] using mul_pos h (show 0 < z.im from hz)
  exact fun h => by rw [h,Complex.zero_im] at e; exact lt_irrefl _ e

lemma path_unit {X : Mat A} (hx : Strict X) {a t : ℝ} (ha : a ≠ 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : IsUnit (path a X t) := by
  by_contra h
  have z : (0:ℂ) ∈ spectrum ℂ (path a X t) := by simpa [spectrum.mem_iff] using h
  obtain ⟨v,hv,k⟩ := eig z
  rw [zero_smul] at k
  rcases ht.1.eq_or_lt with e|e
  · apply hv
    simpa [path,← e, Matrix.smul_mulVec,ha] using k
  have hq : ray v (path a X t) = 0 := by
    change star v ⬝ᵥ _ = _
    rw [k,dotProduct_zero]
  have y := congrArg Complex.im hq
  simp [path,Complex.mul_im,herm_im Matrix.isHermitian_one] at y
  exact y.elim e.ne' (hx v hv).ne'

lemma path_cont {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (fun t => (path a X t)⁻¹) (Set.Icc 0 1) := by
  intro t ht
  exact ((inv_cont (path_unit hx ha ht)).comp
    (show ContinuousAt (path a X) t by unfold path; fun_prop)).continuousWithinAt

lemma kern_cont {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0) :
    ContinuousOn (kern a X) (Set.Icc 0 1) :=
  continuousOn_const.mul (path_cont hx ha)

lemma log_scalar {a : ℝ} (ha : a = 1 ∨ a = -1) {z : ℂ} (hz : z ∈ upper) :
    Complex.log z = Complex.log (a:ℂ) +
      ∫ t : ℝ in (0:ℝ)..1, (z-a) * (line a z t)⁻¹ := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have c : ContinuousOn (fun t => (line a z t)⁻¹) (Set.Icc 0 1) :=
    (show Continuous (line a z) by unfold line; fun_prop).continuousOn.inv₀ (fun _ => line_ne hn hz)
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun t => Complex.log ((a:ℂ)*line a z t)) ((z-a)*(line a z t)⁻¹) t := by
    have d : HasDerivAt (fun w : ℂ => (1-w)*a + w*z) (z-a) (t:ℂ) := by
      have p := hasDerivAt_id' (t:ℂ)
      have f := ((p.const_sub 1).mul_const (a:ℂ)).add (p.mul_const z)
      simpa [sub_eq_add_neg,add_comm] using! f
    have s : (a:ℂ)*line a z t ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases ht.1.eq_or_lt with e|e
      · left; rcases ha with rfl|rfl <;> simp [line,← e]
      right
      simpa [line,Complex.mul_im] using mul_ne_zero hn (mul_pos e (show 0 < z.im from hz)).ne'
    have u := (Complex.hasDerivAt_log s).comp (t:ℂ) (d.const_mul (a:ℂ))
    have e : (z-a)*(line a z t)⁻¹ = ((a:ℂ)*line a z t)⁻¹ * ((a:ℂ)*(z-a)) := by
      have n := Complex.ofReal_ne_zero.mpr hn
      have m := line_ne hn hz ht
      field_simp
    rw [e]
    exact u.comp_ofReal
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Complex.log ((a:ℂ)*line a z t)) (f' := fun t => (z-a)*(line a z t)⁻¹)
    (a := (0:ℝ)) (b := 1) (fun t ht => h t (by simpa using ht))
    ((continuousOn_const.mul c).intervalIntegrable_of_Icc zero_le_one)
  rw [eq]
  rcases ha with rfl|rfl
  · simp [line]
  simp [line,Complex.log_neg_one]
  apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos
    (show 0 < z.im from hz)] <;> ring

def divided (a : ℝ) (X : Mat A) (z : ℂ) :=
  ∫ t : ℝ in (0:ℝ)..1, (line a z t)⁻¹ • (path a X t)⁻¹

lemma div_diff {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0) :
    DifferentiableOn ℂ (divided a X) upper := by
  have c : ContinuousOn (fun p : ℂ × ℝ => (line a p.1 p.2)⁻¹) (upper ×ˢ Set.Icc 0 1) :=
    (show Continuous (fun p : ℂ × ℝ => line a p.1 p.2) by unfold line; fun_prop).continuousOn.inv₀
      (fun _ h => line_ne ha h.1 h.2)
  have d : ContinuousOn (fun p : ℂ × ℝ => (path a X p.2)⁻¹) (upper ×ˢ Set.Icc 0 1) :=
    (path_cont hx ha).comp continuous_snd.continuousOn fun _ h => h.2
  refine holo_int (f := fun z t => (line a z t)⁻¹ • (path a X t)⁻¹)
    (g := fun z t => (-(t:ℂ) * ((line a z t)⁻¹)^2) • (path a X t)⁻¹)
    (c.smul d) ?_ ?_
  · have e : ContinuousOn (fun p : ℂ × ℝ => -(p.2:ℂ)) (upper ×ˢ Set.Icc 0 1) := by fun_prop
    exact (e.mul (c.pow 2)).smul d
  intro z hz t ht
  have u : HasDerivAt (fun z => line a z t) (t:ℂ) z := by
    simpa [line] using (((hasDerivAt_id' z).const_mul (t:ℂ)).const_add ((1-(t:ℂ))*a))
  have p := (u.inv (line_ne ha hz ht)).smul_const (path a X t)⁻¹
  simpa only [div_eq_mul_inv, inv_pow, Pi.inv_apply] using! p

lemma kernel_id {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0)
    {z : ℂ} (hz : z ∈ upper) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (a:ℂ) • (subX X z * ((line a z t)⁻¹ • (path a X t)⁻¹)) =
      ((z-a) * (line a z t)⁻¹) • (1 : Mat A) - kern a X t := by
  have u := path_unit hx ha ht
  have l := line_ne ha hz ht
  apply u.mul_right_cancel
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (detu u),
    Matrix.mul_one, Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,kern,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (detu u),Matrix.mul_one]
  apply smul_right_injective _ l
  dsimp only
  rw [smul_comm (line a z t) (a:ℂ),smul_inv_smul₀ l, smul_sub,smul_smul, mul_left_comm, mul_inv_cancel₀ l, mul_one]
  unfold subX path line
  module

lemma log_id {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a = 1 ∨ a = -1)
    {z : ℂ} (hz : z ∈ upper) :
    subX X z * ((a:ℂ) • divided a X z) = Complex.log z • 1 - seg a X := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have c : ContinuousOn (fun t => (line a z t)⁻¹) (Set.Icc 0 1) :=
    (show Continuous (line a z) by unfold line; fun_prop).continuousOn.inv₀ (fun _ => line_ne hn hz)
  have f := (c.smul (path_cont hx hn)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let L := (LinearMap.mulLeft ℂ (subX X z)).toContinuousLinearMap
  have eq : subX X z * divided a X z =
      ∫ t : ℝ in (0:ℝ)..1, subX X z * ((line a z t)⁻¹ • (path a X t)⁻¹) :=
    (L.intervalIntegral_comp_comm f).symm
  have g : IntervalIntegrable (fun t => ((z-a) * (line a z t)⁻¹) • (1 : Mat A)) volume 0 1 :=
    ((continuousOn_const.mul c).smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [Matrix.mul_smul,eq, ← intervalIntegral.integral_smul, intervalIntegral.integral_congr (g := fun t => ((z-a)*(line a z t)⁻¹) • (1 : Mat A) -
    kern a X t) (fun t ht => kernel_id hx hn hz (by simpa using ht)),intervalIntegral.integral_sub g
    ((kern_cont hx hn).intervalIntegrable_of_Icc zero_le_one),intervalIntegral.integral_smul_const,
    log_scalar ha hz, add_smul,seg]
  abel

lemma inupper {c : ℂ} {r : ℝ} (h : r < c.im) : Metric.closedBall c r ⊆ upper := by
  intro z hz
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have e := (neg_le_abs (z-c).im).trans (Complex.abs_im_le_norm _)
  rw [Complex.sub_im] at e
  change 0 < z.im
  linarith

lemma intlog {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a = 1 ∨ a = -1)
    {c : ℂ} {r : ℝ} (h : UpperLogContour X c r) :
    circleIntegral (fun z => Complex.log z • (subX X z)⁻¹) c r =
      (2 * (π:ℂ) * Complex.I) • seg a X := by
  have hn : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
  have b := inupper h.2.1
  have hr := h.1.le
  let F := fun z => (subX X z)⁻¹
  let L := (LinearMap.mulRight ℂ (seg a X)).toContinuousLinearMap
  have u (z) (hz : z ∈ Metric.sphere c r) : IsUnit (subX X z) :=
    sub_unit (fun p => (ne_of_lt (Metric.mem_ball.mp (h.2.2 p))) hz)
  have fc : ContinuousOn F (Metric.sphere c r) := by
    intro z hz
    exact ((inv_cont (u z hz)).comp
      (show ContinuousAt (subX X) z by unfold subX; fun_prop)).continuousWithinAt
  let H := fun z => (a:ℂ) • divided a X z
  have dd : DifferentiableOn ℂ H (Metric.closedBall c r) := (differentiableOn_const (a:ℂ)).smul ((div_diff hx hn).mono b)
  have dc : DiffContOnCl ℂ H (Metric.ball c r) :=
    ⟨dd.mono Metric.ball_subset_closedBall, dd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have eq : circleIntegral (fun z => L (F z)) c r = L (circleIntegral F c r) := by
    rw [circleIntegral,circleIntegral,← L.intervalIntegral_comp_comm (fc.circleIntegrable hr).out]
    exact intervalIntegral.integral_congr fun t _ => (map_smul L _ _).symm
  have e : circleIntegral (fun z => Complex.log z • (subX X z)⁻¹) c r =
      circleIntegral (fun z => H z + L (F z)) c r := by
    apply circleIntegral.integral_congr hr
    intro z hz
    have t := log_id hx ha (b (Metric.sphere_subset_closedBall hz))
    have k := congrArg (fun M : Mat A => (subX X z)⁻¹ * M) t
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (detu (u z hz)),Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one] at k
    exact (eq_sub_iff_add_eq.mp k).symm
  have li : CircleIntegrable (fun z => L (F z)) c r := (L.continuous.comp_continuousOn fc).circleIntegrable hr
  rw [e,circleIntegral.integral_add (dd.continuousOn.mono Metric.sphere_subset_closedBall |>.circleIntegrable hr)
    li,eq,dc.circleIntegral_eq_zero hr,zero_add,
    show circleIntegral F c r = _ from invcircle h,map_smul]
  change _ • ((1:Mat A)*seg a X) = _
  rw [Matrix.one_mul]

lemma log_eq [Nonempty A] {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    principalLog X = seg a X := by
  have h := contour hx
  rw [principalLog,dif_pos h]
  have nn : 2 * (π:ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (congrArg (fun Z : Mat A => (2 * (π:ℂ) * Complex.I)⁻¹ • Z)
    (intlog hx ha (Classical.choose_spec h))).trans (inv_smul_smul₀ nn _)

lemma im_kernel {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0)
    {v : A → ℂ} (hv : v ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < a * (ray v (kern a X t)).im := by
  let w := (path a X t)⁻¹ *ᵥ v
  let u := (X - (a:ℂ) • 1) *ᵥ w
  have p : path a X t *ᵥ w = v := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (detu (path_unit hx ha ht)),Matrix.one_mulVec]
  have wn : w ≠ 0 := by intro h; rw [h,Matrix.mulVec_zero] at p; exact hv p.symm
  have v' : v = (a:ℂ) • w + (t:ℂ) • u := by
    calc
      _ = path a X t *ᵥ w := p.symm
      _ = _ := by
        simp only [path,u,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
        module
  have e : ray v (kern a X t) = star v ⬝ᵥ u := by
    unfold u w
    rw [Matrix.mulVec_mulVec]
    rfl
  have real (y : A → ℂ) : (star y ⬝ᵥ y).im = 0 := by
    have h := herm_im (Matrix.isHermitian_one (n := A) (α := ℂ)) y
    simpa [ray] using h
  have eu : (star w ⬝ᵥ u).im = (ray w X).im := by
    unfold u
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,Complex.sub_im,Complex.mul_im,real,Complex.ofReal_im]
    simp [ray]
  rw [e,v',star_add,star_smul,star_smul,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [Complex.star_def, Complex.conj_ofReal,smul_eq_mul,Complex.add_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,real,eu,zero_mul,mul_zero,add_zero,← mul_assoc]
  exact mul_pos (mul_self_pos.mpr ha) (hx w wn)

lemma im_seg {X : Mat A} (hx : Strict X) {a : ℝ} (ha : a ≠ 0)
    {v : A → ℂ} (hv : v ≠ 0) :
    0 < a * ((ray v (seg a X)).im - (Complex.log (a:ℂ)).im * (ray v 1).re) := by
  let L := Complex.imCLM.comp ((ray v).toContinuousLinearMap.restrictScalars ℝ)
  have c := kern_cont hx ha
  have eq : (ray v (∫ t : ℝ in (0:ℝ)..1, kern a X t)).im =
      ∫ t : ℝ in (0:ℝ)..1, L (kern a X t) :=
    (L.intervalIntegral_comp_comm (c.intervalIntegrable_of_Icc zero_le_one)).symm
  rw [seg,map_add,map_smul,smul_eq_mul,Complex.add_im,Complex.mul_im,
    herm_im Matrix.isHermitian_one,mul_zero,zero_add,add_sub_cancel_left,eq,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_pos zero_lt_one
    (continuousOn_const.mul (L.continuous.comp_continuousOn c))
    (fun t h => (im_kernel hx ha hv (Set.Ioc_subset_Icc_self h)).le)
    ⟨0,Set.left_mem_Icc.mpr zero_le_one,im_kernel hx ha hv (Set.left_mem_Icc.mpr zero_le_one)⟩

lemma strip [Nonempty A] {X K : Mat A} (hx : Strict X) (hk : K.IsHermitian)
    {v : A → ℂ} (hv : v ≠ 0) {z : ℂ} (e : (K + principalLog X) *ᵥ v = z • v) :
    0 < z.im ∧ z.im < π := by
  have y := ray_eig e
  rw [map_add,Complex.add_im,herm_im hk,zero_add] at y
  have l := im_seg hx one_ne_zero hv
  have r := im_seg hx (neg_ne_zero.mpr one_ne_zero) hv
  rw [← log_eq hx (Or.inl rfl),y] at l
  rw [← log_eq hx (Or.inr rfl),y] at r
  simp only [Complex.ofReal_neg,Complex.ofReal_one,Complex.log_one,Complex.zero_im,zero_mul,
    sub_zero,one_mul,Complex.log_neg_one,Complex.mul_I_im,Complex.ofReal_re,neg_one_mul,
    neg_sub,sub_pos] at l r
  exact ⟨pos_of_mul_pos_left l (ray_pos PosDef.one hv).le,
    lt_of_mul_lt_mul_right r (ray_pos PosDef.one hv).le⟩

lemma deriv_inv {f : ℂ → Mat A} {z : ℂ} {D : Mat A}
    (d : HasDerivAt f D z) (u : IsUnit (f z)) :
    HasDerivAt (fun y => (f y)⁻¹) (-((f z)⁻¹ * D * (f z)⁻¹)) z := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℂ) u.unit).comp_hasDerivAt z d
  simp only [Matrix.nonsing_inv_eq_ringInverse, u.unit_spec,← Ring.inverse_unit] at *
  exact h

lemma log_diff [Nonempty A] {R B : Mat A} (hr : R.PosDef) (hb : B.IsHermitian) :
    DifferentiableOn ℂ (fun z => principalLog (z • R + B)) upper := by
  let X := fun z : ℂ => z • R + B
  let P := fun z t => path 1 (X z) t
  let N := fun z t => (P z t)⁻¹
  let F := fun z t => kern 1 (X z) t
  let G := fun z t => R * N z t + (X z - ((1:ℝ):ℂ) • 1) *
    (-(N z t * ((t:ℂ) • R) * N z t))
  have u (z) (hz : z ∈ upper) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      IsUnit (P z t) := path_unit (pencil hr hb hz) one_ne_zero ht
  have c : ContinuousOn (Function.uncurry N) (upper ×ˢ Set.Icc 0 1) := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    apply ContinuousAt.continuousWithinAt
    have unit : IsUnit (Function.uncurry P (z,t)) := u z hz t ht
    exact (inv_cont unit).comp
      (show ContinuousAt (Function.uncurry P) (z,t) by unfold Function.uncurry P path X; fun_prop)
  have g : DifferentiableOn ℂ (fun z => ∫ t : ℝ in (0:ℝ)..1, F z t) upper := by
    have a : ContinuousOn (fun p : ℂ × ℝ => X p.1 - ((1:ℝ):ℂ) • 1) (upper ×ˢ Set.Icc 0 1) := by
      unfold X; fun_prop
    have b : ContinuousOn (fun p : ℂ × ℝ => (p.2:ℂ) • R) (upper ×ˢ Set.Icc 0 1) := by fun_prop
    refine holo_int (f := F) (g := G) (a.mul c)
      ((continuousOn_const.mul c).add (a.mul ((c.mul b).mul c).neg)) ?_
    intro z hz t ht
    have d : HasDerivAt X R z := by
      simpa [X] using! (((hasDerivAt_id' z).smul_const R).add_const B)
    have k : HasDerivAt (fun z => P z t) ((t:ℂ) • R) z :=
      (d.const_smul (t:ℂ)).const_add _
    have m := deriv_inv k (u z hz t ht)
    exact (d.sub_const (((1:ℝ):ℂ) • (1 : Mat A))).mul m
  have p : DifferentiableOn ℂ (fun z => seg 1 (X z)) upper :=
    (differentiableOn_const _).add g
  exact p.congr (fun z hz => log_eq (pencil hr hb hz) (Or.inl rfl))

lemma trace_diff [Nonempty A] (K : Mat A) {R B : Mat A} (hr : R.PosDef) (hb : B.IsHermitian) :
    AnalyticOnNhd ℂ (epsteinTrace K R B) upper := by
  let L := (Matrix.traceLinearMap A ℂ ℂ).toContinuousLinearMap
  rw [Complex.analyticOnNhd_iff_differentiableOn uopen]
  intro z hz
  have a := ((differentiableOn_const K).add (log_diff hr hb)).differentiableAt (uopen.mem_nhds hz)
  have b := (NormedSpace.exp_analytic (𝕂 := ℂ) (K + principalLog (z • R + B))).differentiableAt
  exact (L.differentiableAt.comp z (b.comp z a)).differentiableWithinAt

lemma exp_vec {Y : Mat A} {v : A → ℂ} {z : ℂ} (e : Y *ᵥ v = z • v) :
    NormedSpace.exp Y *ᵥ v = Complex.exp z • v := by
  let L : Mat A →ₗ[ℂ] (A → ℂ) := {
    toFun := fun X => X *ᵥ v
    map_add' := fun X W => Matrix.add_mulVec _ _ _
    map_smul' := fun c X => Matrix.smul_mulVec _ _ _ }
  have pow (n : ℕ) : Y ^ n *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih, Matrix.mulVec_smul,e, smul_smul,pow_succ]
  have a := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) Y).mapL L.toContinuousLinearMap
  have b := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  apply a.unique
  convert! b using 1
  funext n
  rw [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries_apply_eq]
  simp [L,pow,smul_smul]

lemma spectral_exp {Y : Mat A} {w : ℂ} (h : w ∈ spectrum ℂ (NormedSpace.exp Y)) :
    ∃ z : ℂ, w = Complex.exp z ∧ ∃ v : A → ℂ, v ≠ 0 ∧ Y *ᵥ v = z • v := by
  let T := NormedSpace.exp Y
  let E := Module.End.eigenspace T.mulVecLin w
  have sub : ∀ v ∈ E, Y.mulVecLin v ∈ E := by
    intro v hv
    have a : T *ᵥ v = w • v := Module.End.mem_eigenspace_iff.mp hv
    have b : T * Y = Y * T := (Commute.refl Y).exp_left.eq
    apply Module.End.mem_eigenspace_iff.mpr
    change T *ᵥ Y *ᵥ v = w • Y *ᵥ v
    rw [Matrix.mulVec_mulVec,b,← Matrix.mulVec_mulVec,a,Matrix.mulVec_smul]
  obtain ⟨u,hu,m⟩ := eig h
  have he : u ∈ E := Module.End.mem_eigenspace_iff.mpr m
  letI : Nontrivial E := ⟨⟨⟨u,he⟩,0,fun k => hu (congrArg Subtype.val k)⟩⟩
  let S : Module.End ℂ E := Y.mulVecLin.restrict sub
  obtain ⟨z,hz⟩ := S.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have p : v.val ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have e : Y *ᵥ v.val = z • v.val := congrArg Subtype.val hv.apply_eq_smul
  have t : T *ᵥ v.val = w • v.val := Module.End.mem_eigenspace_iff.mp v.property
  exact ⟨z,smul_left_injective ℂ p (t.symm.trans (exp_vec e)),v.val,p,e⟩

lemma sum_im {s : Multiset ℂ} (h : ∀ z ∈ s, 0 < z.im) :
    0 ≤ s.sum.im ∧ (s ≠ 0 → 0 < s.sum.im) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have p := (ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))).1
    have e := h z (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,Complex.add_im]
    exact ⟨add_nonneg e.le p,fun _ => add_pos_of_pos_of_nonneg e p⟩

lemma trace_pos [Nonempty A] {X K : Mat A} (hx : Strict X) (hk : K.IsHermitian) :
    0 < (NormedSpace.exp (K + principalLog X)).trace.im := by
  let Y := K + principalLog X
  let T := NormedSpace.exp Y
  have m (z) : z ∈ T.charpoly.roots ↔ z ∈ spectrum ℂ T := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic T).ne_zero,Matrix.mem_spectrum_iff_isRoot_charpoly]
  have ne : T.charpoly.roots ≠ 0 := by
    obtain ⟨w,hw⟩ := spectrum.nonempty T
    have e := (m w).mpr hw
    intro r
    rw [r] at e
    exact Multiset.notMem_zero _ e
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (sum_im (s := T.charpoly.roots) ?_).2 ne
  intro w hw
  obtain ⟨z,rfl,v,hv,e⟩ := spectral_exp (Y := Y) ((m w).mp hw)
  have a := strip hx hk hv e
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi a.1 a.2)
end UpperCalc

open UpperCalc
theorem solution {A : Type}
    [Fintype A]
    [DecidableEq A]
    [Nonempty A] (R K B : Mat A) (hR : R.PosDef) (hK : K.IsHermitian) (hB : B.IsHermitian) :
    AnalyticOnNhd ℂ (epsteinTrace K R B) {z : ℂ | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im →
        (∃ cr : ℂ × ℝ, UpperLogContour (z • R + B) cr.1 cr.2) ∧
        0 < (epsteinTrace K R B z).im := by
  exact ⟨trace_diff K hR hB,fun z hz => ⟨contour (pencil hR hB hz),
    trace_pos (pencil hR hB hz) hK⟩⟩

end
