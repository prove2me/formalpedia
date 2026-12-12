-- Prove2me | solution 1 for QMCTriFree.Circuit.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:28:53.71933+00:00
-- url     : https://prove2.me/submissions/df1e53ba-b525-4bee-b14b-98459970cc27

import Mathlib
import Theorems.hex_3f.hex_1e.Thm_QMCTriFree_Circuit_lemma_11
import Definitions.hex_09.hex_21.Def_QMCTriFree_Circuit_Algorithm
noncomputable section

set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix Bool Bool ℂ

lemma p_mul (x y : V) :
    pauliVec x * pauliVec y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Mat) + Complex.I • pauliVec (x ⨯₃ y) := by
  ext i j : 1
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ, Matrix.mul_apply, cross_apply, vec3_dotProduct] <;> ring

lemma p_trace (x : V) : (pauliVec x).trace = 0 := by
  simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
    QAlgorithms.pauliZ, Matrix.trace, Matrix.diag]

lemma p_zero : pauliVec 0 = 0 := by simp [pauliVec]
lemma p_neg (x : V) : pauliVec (-x) = -pauliVec x := by
  simp [pauliVec, Finset.sum_neg_distrib]
lemma p_sq {x : V} (h : x ⬝ᵥ x = 1) : pauliVec x * pauliVec x = 1 := by
  simp [p_mul, h, p_zero]

lemma p_anti {x y : V} (h : x ⬝ᵥ y = 0) : pauliVec x * pauliVec y = -(pauliVec y * pauliVec x) := by
  rw [p_mul, p_mul, dotProduct_comm y x, h, ← cross_anticomm x y, p_neg]
  simp

lemma tr_p_mul (x y : V) :
    (pauliVec x * pauliVec y).trace = 2*((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [p_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p_trace, smul_eq_mul, mul_comm]

lemma tr_rho (x : V) : (rho1 x).trace = 1 := by
  simp [rho1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p_trace]

lemma tr_p_rho (x y : V) :
    (pauliVec x * rho1 y).trace = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [rho1, Matrix.mul_smul, mul_add, mul_one, Matrix.trace_smul, Matrix.trace_add,
    p_trace, tr_p_mul, smul_eq_mul]
  ring

def amp (u v m n : V) := (rho1 u * pauliVec n * rho1 v * pauliVec m).trace

def L (u m n : V) := (u ⨯₃ m) ⬝ᵥ n
def B (u v m n : V) := m ⬝ᵥ n - (u ⨯₃ m) ⬝ᵥ (v ⨯₃ n)

lemma p_rho {u m : V} (h : m ⬝ᵥ u = 0) :
    pauliVec m * rho1 u = (1/2 : ℂ) • (pauliVec m - Complex.I • pauliVec (u ⨯₃ m)) := by
  rw [rho1, Matrix.mul_smul, mul_add, mul_one, p_mul, h, ← cross_anticomm u m, p_neg]
  simp [sub_eq_add_neg]

lemma amp_calc {u v m n : V} (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    amp u v m n = (B u v m n : ℂ)/2 -
      Complex.I * (((L u m n : ℂ) + L v n m)/2) := by
  unfold amp
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_assoc (pauliVec m * rho1 u),
    p_rho h, p_rho k, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub,
    tr_p_mul, B, L, Complex.ofReal_sub, dotProduct_comm m (v ⨯₃ n)]
  apply Complex.ext <;> simp <;> ring

lemma amp_im {u v m n : V} (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    (amp u v m n).im = -(L u m n + L v n m)/2 := by
  rw [amp_calc h k]; simp; ring

lemma frame {u m : V} (hu : u ⬝ᵥ u = 1) (hm : m ⬝ᵥ m = 1) (h : m ⬝ᵥ u = 0) (x : V) :
    (u ⬝ᵥ x)^2 + (m ⬝ᵥ x)^2 + ((u ⨯₃ m) ⬝ᵥ x)^2 = x ⬝ᵥ x := by
  have e := cross_dot_cross (u ⨯₃ m) x (u ⨯₃ m) x
  rw [cross_cross_eq_smul_sub_smul, cross_dot_cross, hu, hm, dotProduct_comm u m, h,
    dotProduct_comm x (u ⨯₃ m)] at e
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, hu, hm, h, dotProduct_comm u m, h] at e
  simp only [smul_eq_mul] at e
  nlinarith

lemma amp_norm {u v m n : V} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    ‖amp u v m n‖ = 1/2 * (1-u ⬝ᵥ v) := by
  have ea : m ⨯₃ (u ⨯₃ m) = u := by simp [cross_cross_eq_smul_sub_smul', hm, dotProduct_comm u m, h]
  have eb : n ⨯₃ (v ⨯₃ n) = v := by simp [cross_cross_eq_smul_sub_smul', hn, dotProduct_comm v n, k]
  have ec := cross_dot_cross m (u ⨯₃ m) n (v ⨯₃ n)
  rw [ea, eb] at ec
  have f1 := frame hu hm h n
  have f2 := frame hu hm h (v ⨯₃ n)
  have f3 := frame hv hn k u
  rw [cross_dot_cross v n v n, hv, hn, k] at f2
  rw [dotProduct_comm v u, dotProduct_comm n u, dotProduct_comm (v ⨯₃ n) u] at f3
  have hle : u ⬝ᵥ v ≤ 1 := by nlinarith [sq_nonneg (u ⬝ᵥ n), sq_nonneg (u ⬝ᵥ (v ⨯₃ n))]
  apply (pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ 1/2 * (1-u ⬝ᵥ v)) two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply, amp_calc h k]
  simp [B, L, dotProduct_comm (v ⨯₃ n) m]
  nlinarith

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
lemma gauss_dot {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∀ᵐ x ∂(gaussVec d), x ⬝ᵥ u ≠ 0 := by
  let U : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) U
  have hU : U ≠ 0 := by intro h; exact hu (congrArg WithLp.ofLp h)
  have hL : L ≠ 0 := by simpa [L] using hU
  have hh : MeasurePreserving (WithLp.toLp 2) (gaussVec d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have he : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      gaussianReal 0 (‖L‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, integral_strongDual_stdGaussian]
  have hae : ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), L x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change stdGaussian _ (L ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton _), he]
    apply gaussianReal_absolutelyContinuous _ _ (measure_singleton _)
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  filter_upwards [hh.quasiMeasurePreserving.ae hae] with x hx
  simpa [L, U, EuclideanSpace.inner_eq_star_dotProduct] using hx

def perp (u g : V) := g - (g ⬝ᵥ u) • u

lemma perp_orth {u : V} (hu : u ⬝ᵥ u = 1) (g : V) : perp u g ⬝ᵥ u = 0 := by
  simp [perp, sub_dotProduct, smul_dotProduct, hu]

lemma perp_ne {u : V} (hu : u ⬝ᵥ u = 1) :
    ∀ᵐ g ∂(gaussVec 3), perp u g ≠ 0 := by
  have h : ∃ x, perp u x ≠ 0 := by
    by_contra! h
    have hh (i : Fin 3) : (1:ℝ) = u i * u i := by
      have hi := congrFun (sub_eq_zero.mp (h (Pi.single i 1))) i
      simpa [Pi.single_apply, dotProduct] using hi
    rw [vec3_dotProduct, ← hh, ← hh, ← hh] at hu
    norm_num at hu
  obtain ⟨x, hx⟩ := h
  filter_upwards [gauss_dot hx] with g hg
  intro he
  apply hg
  calc
    _ = ((g ⬝ᵥ u) • u) ⬝ᵥ perp u x := congrArg (· ⬝ᵥ perp u x) (sub_eq_zero.mp he)
    _ = 0 := by rw [smul_dotProduct, dotProduct_comm u (perp u x), perp_orth hu, smul_zero]

lemma normal_unit {x : V} (hx : x ≠ 0) :
    QMCTriFree.Circuit.normalize x ⬝ᵥ QMCTriFree.Circuit.normalize x = 1 := by
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [QMCTriFree.Circuit.normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

variable {n : ℕ}
lemma equator_orth {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (g : Fin n → V) (i : Fin n) : equator v g i ⬝ᵥ v i = 0 := by
  change QMCTriFree.Circuit.normalize (perp (v i) (g i)) ⬝ᵥ v i = 0
  rw [QMCTriFree.Circuit.normalize, smul_dotProduct, perp_orth (hv i), smul_zero]

instance instGaussG (n : ℕ) : IsProbabilityMeasure (gaussG n) := by
  unfold gaussG gaussVec; infer_instance

lemma equator_unit {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) :
    ∀ᵐ g ∂(gaussG n), ∀ i, equator v g i ⬝ᵥ equator v g i = 1 := by
  rw [ae_all_iff]
  intro i
  have : IsProbabilityMeasure (gaussVec 3) := by unfold gaussVec; infer_instance
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => gaussVec 3) i).quasiMeasurePreserving.ae (perp_ne (hv i))]
    with g hg
  exact normal_unit hg
end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri

def tilt (u : V) (t : ℝ) (x : V) := Real.cos t • x + Real.sin t • (u ⨯₃ x)
def rot (u : V) (t : ℝ) (x : V) :=
  tilt u t x + ((1-Real.cos t)*(x ⬝ᵥ u)) • u

lemma tilt_norm {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    tilt u t x ⬝ᵥ tilt u t x = x ⬝ᵥ x - (Real.sin t)^2*(x ⬝ᵥ u)^2 := by
  simp only [tilt, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dot_cross_self, dotProduct_comm (u ⨯₃ x) x, cross_dot_cross, hu, smul_eq_mul, dotProduct_comm u x]
  linear_combination (x ⬝ᵥ x) * Real.sin_sq_add_cos_sq t

lemma tilt_dot (u : V) (t : ℝ) (x : V) : tilt u t x ⬝ᵥ u = Real.cos t*(x ⬝ᵥ u) := by
  simp only [tilt, add_dotProduct, smul_dotProduct, dotProduct_comm (u ⨯₃ x) u, dot_self_cross,
    smul_eq_mul, mul_zero, add_zero]

lemma rot_dot {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) : rot u t x ⬝ᵥ u = x ⬝ᵥ u := by
  rw [rot, add_dotProduct, smul_dotProduct, smul_eq_mul, hu, tilt_dot]; ring

lemma rot_norm {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    rot u t x ⬝ᵥ rot u t x = x ⬝ᵥ x := by
  simp only [rot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_comm u (tilt u t x), tilt_dot, tilt_norm hu, hu, smul_eq_mul]
  linear_combination -(x ⬝ᵥ u)^2 * Real.sin_sq_add_cos_sq t

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def rotIso {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) : E3 →ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (rot u t x.ofLp)
  map_add' x y := by
    simp only [rot, tilt, WithLp.ofLp_add, map_add, smul_add, add_dotProduct, mul_add, add_smul,
      WithLp.toLp_add]
    abel
  map_smul' a x := by
    simp only [rot, tilt, WithLp.ofLp_smul, map_smul, smul_dotProduct, smul_eq_mul,
      RingHom.id_apply, smul_add, ← WithLp.toLp_smul, smul_smul]
    simp [mul_assoc, mul_comm]
  norm_map' x := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    exact rot_norm hu t x.ofLp

lemma rot_preserve {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    MeasurePreserving (rot u t) (gaussVec 3) (gaussVec 3) := by
  let f := (rotIso hu t).toLinearIsometryEquiv rfl
  have h1 : MeasurePreserving (WithLp.toLp 2) (gaussVec 3) (stdGaussian E3) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving f (stdGaussian E3) (stdGaussian E3) :=
    ⟨f.continuous.measurable, stdGaussian_map f⟩
  have h3 : MeasurePreserving (WithLp.ofLp : E3 → V) (stdGaussian E3) (gaussVec 3) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
    exact Measure.map_id
  exact h3.comp (h2.comp h1)

lemma rot_perp {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    perp u (rot u t x) = tilt u t (perp u x) := by
  unfold perp
  rw [rot_dot hu]
  simp only [rot, tilt, map_sub, map_smul, cross_self, smul_zero, sub_zero, smul_sub,
    smul_smul, sub_mul, one_mul, sub_smul]
  abel

lemma rot_equator {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    QMCTriFree.Circuit.normalize (perp u (rot u t x)) =
      tilt u t (QMCTriFree.Circuit.normalize (perp u x)) := by
  rw [rot_perp hu, QMCTriFree.Circuit.normalize, tilt_norm hu, perp_orth hu]
  simp only [QMCTriFree.Circuit.normalize, tilt, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_mul, sub_zero, map_smul, smul_add, smul_smul, mul_comm]

lemma tilt_cross {u m : V} (hu : u ⬝ᵥ u = 1) (hm : m ⬝ᵥ u = 0) (t : ℝ) :
    u ⨯₃ tilt u t m = Real.cos t • (u ⨯₃ m) - Real.sin t • m := by
  simp [tilt, map_add, map_smul, cross_cross_eq_smul_sub_smul', hu,
    dotProduct_comm u m, hm, sub_eq_add_neg]

lemma amp_tilt {u v m n : V} (hu : u ⬝ᵥ u = 1) (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) (t : ℝ) :
    amp u v (tilt u t m) n = Complex.exp ((t:ℂ)*Complex.I) * amp u v m n := by
  have he : tilt u t m ⬝ᵥ u = 0 := by rw [tilt_dot,h,mul_zero]
  rw [amp_calc he k, amp_calc h k, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold B L
  rw [tilt_cross hu h]
  simp only [tilt, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (v ⨯₃ n) m, dotProduct_comm (v ⨯₃ n) (u ⨯₃ m)]
  apply Complex.ext <;> simp <;> ring

lemma amp_symm (u v m n : V) : amp u v m n = amp v u n m := by
  unfold amp
  rw [mul_assoc (rho1 u * _), Matrix.trace_mul_comm, ← mul_assoc]

variable {n : ℕ}
def spin (v : Fin n → V) (t : Fin n → ℝ) (g : Fin n → V) (i : Fin n) := rot (v i) (t i) (g i)

lemma spin_preserve {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (t : Fin n → ℝ) :
    MeasurePreserving (spin v t) (gaussG n) (gaussG n) := by
  have hi : IsProbabilityMeasure (gaussVec 3) := by unfold gaussVec; infer_instance
  have h (i : Fin n) := rot_preserve (hv i) (t i)
  have hi' (i : Fin n) : IsProbabilityMeasure ((gaussVec 3).map (rot (v i) (t i))) :=
    (h i).map_eq.symm ▸ hi
  exact ⟨measurable_pi_lambda _ (fun i => (h i).measurable.comp (measurable_pi_apply i)),
    (Measure.pi_map_pi (μ := fun _ : Fin n => gaussVec 3)
      (f := fun i => rot (v i) (t i)) (fun i => (h i).measurable.aemeasurable)).trans
      (congrArg Measure.pi (funext fun i => (h i).map_eq))⟩

lemma spin_equator {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (t : Fin n → ℝ) (g : Fin n → V) (i : Fin n) :
    equator v (spin v t g) i = tilt (v i) (t i) (equator v g i) :=
  rot_equator (hv i) (t i) (g i)

lemma spin_amp {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (t : Fin n → ℝ) (g : Fin n → V) (i j : Fin n) :
    zval v (equator v (spin v t g)) i j =
      Complex.exp (((t i+t j : ℝ) : ℂ)*Complex.I) * zval v (equator v g) i j := by
  change amp _ _ _ _ = _ * amp _ _ _ _
  rw [spin_equator hv _ _ i, amp_tilt (hv i) (equator_orth hv _ _) (equator_orth hv _ _),
    amp_symm, spin_equator hv _ _ j, amp_tilt (hv j) (equator_orth hv _ _) (equator_orth hv _ _),
    amp_symm, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory Set
open scoped Real
namespace QTri

variable {n : ℕ}

lemma amp_meas (v : Fin n → V) (i j : Fin n) :
    Measurable (fun g => zval v (equator v g) i j) := by
  unfold zval pauliVec equator QMCTriFree.Circuit.normalize dotProduct Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  fun_prop

end QTri

set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
/- Pauli string algebra adapted from the Prove2Me submissions by shivm
(3af6021b-be92-4f4a-b2fa-dbbb2a9111c0) and kmehltretter82
(cb0e8ed9-86be-46e8-bddc-ee1478948961), licensed under Apache-2.0. -/
theorem kA_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    QAlgorithms.kronAll A * QAlgorithms.kronAll B = QAlgorithms.kronAll (fun q => A q * B q) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem kA_ct {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (QAlgorithms.kronAll A)ᴴ = QAlgorithms.kronAll (fun q => (A q)ᴴ) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

theorem kA_one {n : ℕ} :
    QAlgorithms.kronAll (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp [QAlgorithms.kronAll, Matrix.one_apply, Finset.prod_boole, funext_iff]

variable {n : ℕ}
abbrev Ed (n : ℕ) := Fin n × Fin n

lemma kA_trace (A : Fin n → Mat) :
    (QAlgorithms.kronAll A).trace = ∏ k : Fin n, (A k).trace := by
  simp only [QAlgorithms.kronAll, Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact (Fintype.prod_sum (fun k b => A k b b)).symm

lemma embed_one (i : Fin n) : embed i 1 = 1 := by simp [embed, kA_one]
lemma embed_mul (i : Fin n) (A B : Mat) : embed i A * embed i B = embed i (A * B) := by
  unfold embed
  rw [kA_mul]
  congr 1
  funext k
  split <;> simp

lemma embed_add (i : Fin n) (A B : Mat) : embed i (A+B) = embed i A + embed i B := by
  ext x y
  simp only [embed, QAlgorithms.kronAll, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => (if k = i then A else 1) (x k) (y k)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => (if k = i then B else 1) (x k) (y k)) (Finset.mem_univ i)]
  simp only [↓reduceIte, Matrix.add_apply, add_mul]
  congr 2 <;> apply Finset.prod_congr rfl <;> intro j hj <;> simp [Finset.ne_of_mem_erase hj]

lemma embed_smul (i : Fin n) (c : ℂ) (A : Mat) : embed i (c • A) = c • embed i A := by
  ext x y
  simp only [embed, QAlgorithms.kronAll, Matrix.of_apply, Matrix.smul_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun k => (if k = i then A else 1) (x k) (y k)) (Finset.mem_univ i)]
  simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

lemma embed_neg (i : Fin n) (A : Mat) : embed i (-A) = -embed i A := by
  simpa using embed_smul i (-1) A

lemma embed_comm {i j : Fin n} (hij : i ≠ j) (A B : Mat) : Commute (embed i A) (embed j B) := by
  unfold Commute SemiconjBy embed
  rw [kA_mul, kA_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · simp [hk,hij]
  simp [hk]

lemma p_herm (x : V) : (pauliVec x)ᴴ = pauliVec x := by
  ext i j
  cases i <;> cases j <;>
    simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ, Matrix.conjTranspose_apply]

def P (v : Fin n → V) (i : Fin n) := embed i (pauliVec (v i))
def PP (v : Fin n → V) (e : Ed n) := P v e.1 * P v e.2

lemma P_herm (v : Fin n → V) (i : Fin n) : (P v i)ᴴ = P v i := by
  unfold P embed
  rw [kA_ct]
  congr 1
  funext k
  split <;> simp [p_herm]

lemma P_sq {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (i : Fin n) : P v i * P v i = 1 := by
  rw [P, embed_mul, p_sq (hv i), embed_one]

lemma P_comm (v : Fin n → V) (i j : Fin n) : Commute (P v i) (P v j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  exact embed_comm hij _ _

lemma PP_comm (v : Fin n → V) (a b : Ed n) : Commute (PP v a) (PP v b) :=
  ((P_comm v _ _).mul_left (P_comm v _ _)).mul_right ((P_comm v _ _).mul_left (P_comm v _ _))

lemma PP_herm (v : Fin n → V) (e : Ed n) : (PP v e)ᴴ = PP v e := by
  rw [PP, Matrix.conjTranspose_mul, P_herm, P_herm, (P_comm v _ _).eq]

lemma PP_sq {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (e : Ed n) : PP v e * PP v e = 1 := by
  rw [PP, (P_comm v _ _).mul_mul_mul_comm, P_sq hv, P_sq hv, one_mul]

lemma P_rho (v : Fin n → V) (i : Fin n) : Commute (P v i) (rho0 v) := by
  unfold Commute SemiconjBy P embed rho0
  rw [kA_mul, kA_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · simp [hk, rho1, mul_add, add_mul]
  simp [hk]

lemma P_anti {v m : Fin n → V} (h : ∀ i, m i ⬝ᵥ v i = 0) (i : Fin n) :
    P v i * P m i = -(P m i * P v i) := by
  rw [P, P, embed_mul, embed_mul, p_anti (h i), embed_neg]
  simp

lemma P_PP_anti {v m : Fin n → V} (h : ∀ i, m i ⬝ᵥ v i = 0) (e : Ed n) (k : Fin n)
    (he : e.1 ≠ e.2) (hk : k = e.1 ∨ k = e.2) : P v k * PP m e = -(PP m e * P v k) := by
  rcases hk with rfl|rfl
  · rw [PP, ← mul_assoc, P_anti h, neg_mul, mul_assoc, mul_assoc,
      (show Commute (P v e.1) (P m e.2) from embed_comm he _ _).eq]
  rw [PP, (show Commute (P v e.2) (P m e.1) from embed_comm he.symm _ _).left_comm,
    P_anti h, mul_neg, mul_assoc]

lemma tr_pair {i j : Fin n} (hij : i ≠ j) (A B : Mat) (v : Fin n → V) :
    (embed i A * embed j B * rho0 v).trace = (A * rho1 (v i)).trace * (B * rho1 (v j)).trace := by
  unfold embed rho0
  rw [kA_mul, kA_mul, kA_trace, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [↓reduceIte, if_neg hij, if_neg hij.symm, mul_one, one_mul]
  rw [Finset.prod_eq_one]
  · simp
  intro k hk
  have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  have hkj := Finset.ne_of_mem_erase hk
  simp [hki,hkj,tr_rho]

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ}
def turn (A : Op n) (t : ℝ) : Op n :=
  (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • A

lemma turn_adj {A : Op n} (ha : Aᴴ = A) (t : ℝ) :
    (turn A t)ᴴ = turn A (-t) := by
  simp [turn,ha,Matrix.conjTranspose_smul, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma turn_add {A : Op n} (ha : A*A = 1) (t r : ℝ) :
    turn A t * turn A r = turn A (t+r) := by
  simp only [turn, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
    ha, Real.cos_add, Real.sin_add, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  have rearr (a b c d : Op n) : a+b+(c+d) = a+d+(b+c) := by abel
  rw [rearr, ← add_smul, ← add_smul]
  congr 2 <;> apply Complex.ext <;> simp <;> ring

lemma turn_unit {A : Op n} (hh : Aᴴ = A) (ha : A*A = 1) (t : ℝ) :
    (turn A t)ᴴ * turn A t = 1 := by
  rw [turn_adj hh, turn_add ha, neg_add_cancel]
  simp [turn]

lemma turn_comm {Y A : Op n} (h : Commute Y A) (t : ℝ) : Commute Y (turn A t) :=
  ((Commute.one_right _).smul_right _).add_right (h.smul_right _)

def turns (m : Fin n → V) (r : Ed n → ℝ) (e : Ed n) := turn (PP m e) (r e)

lemma turns_comm (m : Fin n → V) (r s : Ed n → ℝ) (e f : Ed n) :
    Commute (turns m r e) (turns m s f) :=
  (turn_comm (turn_comm (PP_comm m e f) _).symm _).symm

lemma circuit_turns (m v : Fin n → V) (w θ : Fin n → Fin n → ℝ) :
    circuit w θ v m = ((edgeList w).map (turns m (fun e =>
      sgn (zval v m e.1 e.2)*θ e.1 e.2))).prod := by
  unfold circuit
  congr 2
  funext e
  simp only [turns, turn, PP, P, sgn, gate]
  split <;> simp

def parity (s : Fin n → Bool) (e : Ed n) := s e.1 != s e.2

def selected (m : Fin n → V) (r : Ed n → ℝ) (s : Fin n → Bool) (e : Ed n) :=
  if parity s e then turn (PP m e) (2*r e) else 1

lemma act (m : Fin n → V) (hm : ∀ i, m i ⬝ᵥ m i = 1) (r : Ed n → ℝ)
    (s : Fin n → Bool) (Y : Op n)
    (hY : ∀ i, P m i * Y = if s i then -(Y*P m i) else Y*P m i) (e : Ed n) :
    (turns m r e)ᴴ * Y * turns m r e = Y * selected m r s e := by
  have h : PP m e * Y = if parity s e then -(Y*PP m e) else Y*PP m e := by
    rw [PP, mul_assoc, hY]
    unfold parity
    cases h1 : s e.1 <;> cases h2 : s e.2 <;>
      simp only [h1, Bool.false_eq_true, ↓reduceIte, mul_neg, ← mul_assoc, hY] <;> simp
  unfold selected turns
  split
  next hpar =>
    rw [if_pos hpar] at h
    have hc : (turn (PP m e) (r e))ᴴ * Y = Y * turn (PP m e) (r e) := by
      rw [turn_adj (PP_herm m e)]
      simp [turn, add_mul, mul_add, h]
    rw [hc, mul_assoc, turn_add (PP_sq hm _), two_mul]
  next hpar =>
    rw [if_neg hpar] at h
    rw [mul_assoc, (turn_comm (show Commute (PP m e) Y from h).symm _).eq,
      ← mul_assoc, turn_unit (PP_herm m e) (PP_sq hm _), one_mul, mul_one]

lemma act_list (m : Fin n → V) (hm : ∀ i, m i ⬝ᵥ m i = 1) (r : Ed n → ℝ)
    (s : Fin n → Bool) (Y : Op n)
    (hY : ∀ i, P m i * Y = if s i then -(Y*P m i) else Y*P m i) (l : List (Ed n)) :
    (l.map (turns m r)).prodᴴ * Y * (l.map (turns m r)).prod =
      Y * (l.map (selected m r s)).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    let U := (l.map (turns m r)).prod
    have hc : Commute (selected m r s e) U := by
      unfold selected
      split
      · apply Commute.list_prod_right
        intro x hx
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
        exact turns_comm m (fun e => 2*r e) r e f
      exact Commute.one_left _
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    change Uᴴ * _ * Y * (_ * U) = _
    rw [mul_assoc, mul_assoc, ← mul_assoc _ Y, ← mul_assoc _ _ U, act m hm r s Y hY,
      mul_assoc Y, hc.eq, ← mul_assoc Y, ← mul_assoc, ← mul_assoc]
    rw [show Uᴴ * Y * U = _ from ih]
    rw [mul_assoc]
    congr 1
    have hc' : Commute (selected m r s e) (l.map (selected m r s)).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
      unfold selected
      split <;> split
      · exact turns_comm m (fun e => 2*r e) (fun e => 2*r e) e f
      all_goals first | exact Commute.one_left _ | exact Commute.one_right _
    exact hc'.symm.eq

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ} {w : Fin n → Fin n → ℝ} {i j : Fin n}

def canon (i j : Fin n) : Ed n := if i < j then (i,j) else (j,i)
def hits (i : Fin n) (e : Ed n) := i = e.1 ∨ i = e.2
instance (i : Fin n) (e : Ed n) : Decidable (hits i e) := by unfold hits; infer_instance

lemma canon_comm (i j : Fin n) : canon i j = canon j i := by
  unfold canon
  split_ifs <;> simp <;> omega

lemma canon_hits {k : Fin n} : hits k (canon i j) ↔ k = i ∨ k = j := by
  unfold canon hits
  split <;> simp [or_comm]

lemma canon_ne {k : Fin n} (hk : k ≠ j) : canon i k ≠ canon i j := by
  unfold canon
  split_ifs <;> simp <;> omega

lemma canon_inj (i : Fin n) : Function.Injective (canon i) := by
  intro k l h
  unfold canon at h
  split_ifs at h <;> simp at h <;> omega

lemma edge_mem {e : Ed n} : e ∈ edgeList w ↔ e.1 < e.2 ∧ w e.1 e.2 ≠ 0 := by
  rcases e with ⟨a,b⟩
  simp [edgeList]

lemma edge_nd (w : Fin n → Fin n → ℝ) : (edgeList w).Nodup := by
  unfold edgeList
  apply List.nodup_flatMap.mpr
  constructor
  · intro k _
    exact ((List.nodup_finRange _).filter _).map (by intro a b h; exact (Prod.mk.inj h).2)
  apply (List.nodup_finRange n).imp
  intro a b hab e ha hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,h⟩ := List.mem_map.mp hb
  exact hab (Prod.mk.inj h).1.symm

lemma edge_canon (hw : IsWeightedGraph w) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    canon i j ∈ edgeList w := by
  rw [edge_mem, canon]
  split
  · exact ⟨by assumption,hwij⟩
  exact ⟨show j < i by omega, by simpa [hw.1 j i] using hwij⟩

lemma edge_hits (hw : IsWeightedGraph w) {e : Ed n} (he : e ∈ edgeList w) (hi : hits i e) :
    ∃ k, k ≠ i ∧ w i k ≠ 0 ∧ e = canon i k := by
  obtain ⟨h,w'⟩ := edge_mem.mp he
  rcases hi with rfl|rfl
  · exact ⟨e.2, h.ne', w', by simp [canon,h]⟩
  exact ⟨e.1, h.ne, by rw [hw.1]; exact w', by rw [canon_comm]; simp [canon,h]⟩

def onPair (s : Fin n → Bool) (i j : Fin n) := ∀ k, k ≠ i → k ≠ j → s k = false

lemma active_hit {s : Fin n → Bool} (hs : onPair s i j) {e : Ed n} (hp : parity s e) :
    hits i e ∨ hits j e := by
  by_contra h
  simp only [hits, not_or] at h
  simp [parity, hs _ (Ne.symm h.1.1) (Ne.symm h.2.1), hs _ (Ne.symm h.1.2) (Ne.symm h.2.2)] at hp

lemma leaf_aux (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) {e : Ed n} (he : e ∈ edgeList w) (hne : e ≠ canon i j)
    (hi : hits i e) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ hits k e ∧ ∀ f ∈ edgeList w, f ≠ e →
      (hits i f ∨ hits j f) → ¬hits k f := by
  obtain ⟨k,hk,hwk,rfl⟩ := edge_hits hw he hi
  have hkj : k ≠ j := by rintro rfl; contradiction
  refine ⟨k,hk,hkj,canon_hits.mpr (.inr rfl),?_⟩
  intro f hf hn hhit hhit'
  rcases hhit with h|h
  · obtain ⟨a,_,_,rfl⟩ := edge_hits hw hf h
    rcases canon_hits.mp hhit' with h|rfl <;> contradiction
  obtain ⟨a,_,hja,rfl⟩ := edge_hits hw hf h
  rcases canon_hits.mp hhit' with h|rfl
  · contradiction
  exact htf i j k hij hkj.symm hk.symm ⟨hwij,hja,hwk⟩

lemma leaf (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) {s : Fin n → Bool} (hs : onPair s i j)
    {e : Ed n} (he : e ∈ edgeList w) (hne : e ≠ canon i j) (hp : parity s e) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ hits k e ∧ ∀ f ∈ edgeList w, f ≠ e → parity s f → ¬hits k f := by
  rcases active_hit hs hp with hi|hj
  · obtain ⟨k,h1,h2,h3,h4⟩ := leaf_aux hw htf hij hwij he hne hi
    exact ⟨k,h1,h2,h3, fun f hf hne' hp' => h4 f hf hne' (active_hit hs hp')⟩
  obtain ⟨k,h1,h2,h3,h4⟩ := leaf_aux hw htf hij.symm (by rw [hw.1]; exact hwij) he
      (by rw [canon_comm]; exact hne) hj
  exact ⟨k,h2,h1,h3, fun f hf hne' hp' => h4 f hf hne' (active_hit hs hp').symm⟩


def side (i j : Fin n) (r : Ed n → ℝ) (e : Ed n) :=
  if hits i e ∧ e ≠ canon i j then Real.cos (2*r e) else 1

def weight (i j : Fin n) (r : Ed n → ℝ) (s : Fin n → Bool) (e : Ed n) :=
  if parity s e ∧ e ≠ canon i j then Real.cos (2*r e) else 1

lemma split_weight (hij : i ≠ j) (hw : IsWeightedGraph w) (r : Ed n → ℝ) {s : Fin n → Bool} (hs : onPair s i j)
    {e : Ed n} (he : e ∈ edgeList w) :
    weight i j r s e = (if s i then side i j r e else 1)*(if s j then side j i r e else 1) := by
  unfold weight side
  rw [canon_comm j i]
  by_cases hc : e = canon i j
  · simp [hc]
  have hp : ¬ (hits i e ∧ hits j e) := by
    rintro ⟨hi,hj⟩
    obtain ⟨k,_,_,rfl⟩ := edge_hits hw he hi
    rcases canon_hits.mp hj with rfl|rfl
    · exact hij rfl
    contradiction
  by_cases a : hits i e
  · have b : ¬ hits j e := fun h => hp ⟨a,h⟩
    obtain ⟨k,hk,_,hke⟩ := edge_hits hw he a
    have hjk : k ≠ j := by rintro rfl; contradiction
    have hx : parity s e = s i := by
      rw [hke]; unfold canon parity; split <;> simp [hs _ hk hjk]
    simp [a,b,hc,hx]
  by_cases b : hits j e
  · obtain ⟨k,hk,_,hke⟩ := edge_hits hw he b
    have hik : k ≠ i := by rintro rfl; rw [canon_comm] at hke; contradiction
    have hx : parity s e = s j := by
      rw [hke]; unfold canon parity; split <;> simp [hs _ hik hk]
    simp [a,b,hc,hx]
  have hx : ¬parity s e := fun h => (active_hit hs h).elim a b
  simp [a,b,hx]

def angR (v m : Fin n → V) (θ : Fin n → Fin n → ℝ) (e : Ed n) :=
  sgn (zval v m e.1 e.2) * θ e.1 e.2

lemma ang_canon (v m : Fin n → V) {θ : Fin n → Fin n → ℝ} (hθ : ∀ a b, θ a b = θ b a)
    (i j : Fin n) : angR v m θ (canon i j) = sgn (zval v m i j) * θ i j := by
  have hz : zval v m j i = zval v m i j := amp_symm _ _ _ _
  unfold canon angR
  split <;> simp [hz,hθ j i]

def env (w θ : Fin n → Fin n → ℝ) (i j : Fin n) :=
  ∏ k ∈ (nbrs w i).erase j, Real.cos (2*θ i k)

lemma prod_side (hw : IsWeightedGraph w) (v m : Fin n → V)
    {θ : Fin n → Fin n → ℝ} (hθ : ∀ a b, θ a b = θ b a) (i j : Fin n) :
    ((edgeList w).map (side i j (angR v m θ))).prod = env w θ i j := by
  rw [← List.prod_toFinset _ (edge_nd _)]
  unfold side env
  rw [← Finset.prod_filter]
  symm
  apply Finset.prod_bij (fun k _ => canon i k)
  · intro k hk
    simp only [Finset.mem_erase, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (edge_canon hw hk.2.1.symm hk.2.2),
      canon_hits.mpr (.inl rfl), canon_ne hk.1⟩
  · exact fun _ _ _ _ h => canon_inj _ h
  · intro e he
    obtain ⟨hem,hi,hne⟩ := Finset.mem_filter.mp he
    obtain ⟨k,hk,hwk,rfl⟩ := edge_hits hw (List.mem_toFinset.mp hem) hi
    exact ⟨k,Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, by simp [nbrs,hk,hwk]⟩,rfl⟩
  intro k _
  rw [ang_canon _ _ hθ]
  unfold sgn
  split <;> simp

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ} {w : Fin n → Fin n → ℝ} {i j : Fin n}
    {v m : Fin n → V} {s : Fin n → Bool}

lemma trace_cancel {S X : Op n} (hs : S*S = 1) (hx : S*X = -(X*S)) : X.trace = 0 := by
  have he : X.trace = -X.trace := by
    calc
      _ = (S*S*X).trace := by rw [hs, one_mul]
      _ = -X.trace := by rw [mul_assoc, hx, mul_neg, Matrix.trace_neg,
        Matrix.trace_mul_comm, mul_assoc, hs, mul_one]
  linear_combination he / 2

lemma off_comm {k : Fin n} {e : Ed n} (h : ¬hits k e) : Commute (P v k) (PP m e) :=
  (show Commute (P v k) (P m e.1) from embed_comm (fun h' => h (.inl h')) _ _).mul_right
    (show Commute (P v k) (P m e.2) from embed_comm (fun h' => h (.inr h')) _ _)

def supp (v : Fin n → V) (i j : Fin n) (Y : Op n) :=
  ∀ k, k ≠ i → k ≠ j → Commute (P v k) Y

lemma trace_cross (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (r : Ed n → ℝ) (hs : onPair s i j)
    (Y : Op n) (hy : supp v i j Y)
    (e : Ed n) (he : e ∈ edgeList w) (hne : e ≠ canon i j) (hp : parity s e)
    (l : List (Ed n)) (hl : l ⊆ edgeList w) (he' : e ∉ l) :
    (Y * PP m e * (l.map (selected m r s)).prod * rho0 v).trace = 0 := by
  obtain ⟨k,hki,hkj,hke,hkf⟩ := leaf hw htf hij hwij hs he hne hp
  have hc : Commute (P v k) (l.map (selected m r s)).prod := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    unfold selected
    split
    next hf' => exact turn_comm (off_comm (hkf f (hl hf) (by rintro rfl; contradiction) hf')) _
    exact Commute.one_right _
  apply trace_cancel (P_sq hv k)
  have ha := P_PP_anti ho e k (edge_mem.mp he).1.ne hke
  have ht := hc.mul_right (P_rho v k)
  rw [mul_assoc (Y*PP m e), ← mul_assoc, (hy k hki hkj).left_comm, ha, mul_neg, neg_mul,
    ← mul_assoc Y, mul_assoc _ (P v k), ht.eq, ← mul_assoc]

lemma strip (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (r : Ed n → ℝ) (hs : onPair s i j)
    (l : List (Ed n)) (hl : l ⊆ edgeList w) (hnd : l.Nodup)
    (Y : Op n) (hy : supp v i j Y) :
    (Y * (l.map (selected m r s)).prod * rho0 v).trace =
      ((l.map (weight i j r s)).prod : ℂ) *
      (Y * (if canon i j ∈ l then selected m r s (canon i j) else 1) * rho0 v).trace := by
  induction l generalizing Y with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he,hl⟩ := List.cons_subset.mp hl
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hnd
    specialize ih hl hnd
    simp only [List.map_cons, List.prod_cons, Complex.ofReal_mul, List.mem_cons]
    by_cases hc : e = canon i j
    · subst e
      have hy' : supp v i j (Y * selected m r s (canon i j)) := by
        intro k hk hk'
        apply (hy k hk hk').mul_right
        unfold selected
        split
        · exact turn_comm (off_comm (by simp [canon_hits, hk, hk'])) _
        exact Commute.one_right _
      rw [← mul_assoc Y, ih _ hy', if_neg hne, mul_one]
      simp [weight]
    simp only [or_iff_right (Ne.symm hc)]
    by_cases hp : parity s e
    · have hz := trace_cross hw htf hij hwij hv ho r hs Y hy e he hc hp l hl hne
      rw [selected, if_pos hp, turn, ← mul_assoc Y, mul_add, Matrix.mul_smul, Matrix.mul_smul,
        mul_one, add_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hz,
        smul_zero, add_zero, smul_eq_mul, ih _ hy, mul_assoc]
      simp [weight, hp, hc, mul_assoc]
    rw [selected, if_neg hp, one_mul, ih _ hy]
    simp [weight, hp]

lemma prod_weight (hw : IsWeightedGraph w) (hij : i ≠ j) (v m : Fin n → V)
    {θ : Fin n → Fin n → ℝ} (hθ : ∀ a b, θ a b = θ b a) (hs : onPair s i j) :
    ((edgeList w).map (weight i j (angR v m θ) s)).prod =
      (if s i then env w θ i j else 1)*(if s j then env w θ j i else 1) := by
  rw [List.map_congr_left (l := edgeList w) (fun _ he => split_weight hij hw (angR v m θ) hs he),
    List.prod_map_mul]
  cases hi : s i <;> cases hj : s j <;> simp [prod_side hw v m hθ]

def obs (ρ Y : Op n) := (Y*ρ).trace

lemma eval_obs (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) {θ : Fin n → Fin n → ℝ} (hθ : ∀ a b, θ a b = θ b a)
    (hs : onPair s i j) (Y : Op n) (hy : supp v i j Y)
    (hY : ∀ k, P m k * Y = if s k then -(Y*P m k) else Y*P m k) :
    obs (outState w θ v m) Y =
      (((if s i then env w θ i j else 1)*(if s j then env w θ j i else 1) : ℝ) : ℂ) *
      obs (rho0 v) (Y * (if s i != s j then turn (PP m (i,j))
        (2*(sgn (zval v m i j)*θ i j)) else 1)) := by
  let r := angR v m θ
  have he : selected m r s (canon i j) = if s i != s j then turn (PP m (i,j))
      (2*(sgn (zval v m i j)*θ i j)) else 1 := by
    have pp : PP m (canon i j) = PP m (i,j) := by
      unfold canon
      split
      · rfl
      exact (P_comm m j i).eq
    have hp : parity s (canon i j) = (s i != s j) := by
      unfold canon parity
      split <;> cases h₁ : s i <;> cases h₂ : s j <;> rfl
    rw [selected, hp, pp, show r _ = _ from ang_canon v m hθ i j]
  rw [obs, outState, ← mul_assoc Y, Matrix.trace_mul_cycle, ← mul_assoc,
      circuit_turns]
  rw [act_list m hm (fun e => sgn (zval v m e.1 e.2)*θ e.1 e.2) s Y hY, strip hw htf hij hwij hv ho _ hs _ (List.Subset.refl _) (edge_nd _) Y hy,
    if_pos (edge_canon hw hij hwij)]
  change (((edgeList w).map (weight i j (angR v m θ) s)).prod : ℂ) *
    (Y * selected m r s (canon i j) * rho0 v).trace = _
  rw [he, prod_weight hw hij v m hθ hs]
  rfl
end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ} {w : Fin n → Fin n → ℝ} {i j : Fin n} {v m : Fin n → V}

def axis (a : Fin 3) : V := Pi.single a 1
def res (x : V) (a : Fin 3) : V := axis a - x a • x

lemma p_axis (a : Fin 3) : pauliVec (axis a) = pauli1 a.succ := by
  simp [pauliVec, axis, Pi.single_apply]

lemma p_res (x : V) (a : Fin 3) :
    pauli1 a.succ = pauliVec (res x a) + (x a : ℂ) • pauliVec x := by
  rw [← p_axis]
  simp only [res, pauliVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, sub_add_cancel]

lemma res_dot {x : V} (hx : x ⬝ᵥ x = 1) (a : Fin 3) : res x a ⬝ᵥ x = 0 := by
  rw [res, sub_dotProduct, smul_dotProduct, hx]
  simp [axis, Pi.single_apply, dotProduct]

lemma tr_res {x u : V} (h : x ⬝ᵥ u = 0) (a : Fin 3) :
    (pauliVec (res x a) * rho1 u).trace = (u a : ℂ) := by
  rw [tr_p_rho, res, sub_dotProduct, smul_dotProduct, h]
  simp [axis, Pi.single_apply, dotProduct]

lemma tr_mix {x u : V} (hx : x ⬝ᵥ x = 1) (a : Fin 3) :
    (pauliVec (res x a) * pauliVec x * rho1 u).trace = -Complex.I * ((u ⨯₃ x) a : ℂ) := by
  rw [p_mul, res_dot hx, Complex.ofReal_zero, zero_smul, zero_add, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, tr_p_rho, dotProduct_comm, triple_product_permutation]
  rw [res, sub_dotProduct, smul_dotProduct, dot_self_cross]
  simp [axis, Pi.single_apply, dotProduct, ← cross_anticomm u x]

lemma obs_pair {A B : Mat} (hij : i ≠ j) :
    obs (rho0 v) (embed i A * embed j B) = (A * rho1 (v i)).trace * (B * rho1 (v j)).trace :=
  tr_pair hij _ _ _

lemma aux_pair {A B : Mat} {b c : Bool}
    (hij : i ≠ j)
    (ha : pauliVec (m i) * A = if b then -(A * pauliVec (m i)) else A * pauliVec (m i))
    (hb : pauliVec (m j) * B = if c then -(B * pauliVec (m j)) else B * pauliVec (m j))
    (k : Fin n) :
    P m k * (embed i A * embed j B) =
      if (if k = i then b else if k = j then c else false) then
        -(embed i A * embed j B * P m k) else embed i A * embed j B * P m k := by
  by_cases hki : k = i
  · subst k
    have hc : Commute (P m i) (embed j B) := embed_comm hij _ _
    rw [if_pos rfl, ← mul_assoc, hc.symm.right_comm, P, embed_mul, embed_mul, ha]
    cases b <;> simp [embed_neg]
  by_cases hkj : k = j
  · subst k
    have hc : Commute (P m j) (embed i A) := embed_comm hij.symm _ _
    rw [if_neg hki, if_pos rfl, hc.left_comm, mul_assoc, P, embed_mul, embed_mul, hb]
    cases c <;> simp [embed_neg]
  simp only [hki, hkj, ↓reduceIte, Bool.false_eq_true]
  exact ((embed_comm hki _ _).mul_right (embed_comm hkj _ _)).eq

variable {θ : Fin n → Fin n → ℝ}
lemma obs_gen (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (hθ : ∀ a b, θ a b = θ b a) {A B : Mat} (b c : Bool)
    (ha : pauliVec (m i) * A = if b then -(A * pauliVec (m i)) else A * pauliVec (m i))
    (hb : pauliVec (m j) * B = if c then -(B * pauliVec (m j)) else B * pauliVec (m j)) :
    obs (outState w θ v m) (embed i A * embed j B) =
      (((if b then env w θ i j else 1)*(if c then env w θ j i else 1) : ℝ) : ℂ) *
      obs (rho0 v) (embed i A * embed j B * (if b != c then turn (PP m (i,j))
        (2*(sgn (zval v m i j)*θ i j)) else 1)) := by
  let s := fun k => if k = i then b else if k = j then c else false
  have hs : onPair s i j := fun k h h' => by simp [s,h,h']
  have hy : supp v i j (embed i A * embed j B) := fun k h h' =>
    (embed_comm h _ _).mul_right (embed_comm h' _ _)
  rw [eval_obs hw htf hij hwij hv hm ho hθ hs _ hy (aux_pair hij ha hb)]
  simp [s,hij.symm]

lemma anti_res {x : V} (hx : x ⬝ᵥ x = 1) (a : Fin 3) :
    pauliVec x * pauliVec (res x a) = -(pauliVec (res x a) * pauliVec x) :=
  p_anti (by rw [dotProduct_comm, res_dot hx])

lemma obs_mix (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (hθ : ∀ a b, θ a b = θ b a) (a : Fin 3) :
    obs (outState w θ v m) (embed i (pauliVec (res (m i) a)) * P m j) =
      ((env w θ i j * (sgn (zval v m i j)*Real.sin (2*θ i j)) * ((v i ⨯₃ m i) a) : ℝ) : ℂ) := by
  rw [P, obs_gen hw htf hij hwij hv hm ho hθ true false (anti_res (hm i) a) rfl]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_bne, Bool.not_false, mul_one]
  have hpair :
      embed i (pauliVec (res (m i) a)) * embed j (pauliVec (m j)) * PP m (i,j) =
        embed i (pauliVec (res (m i) a) * pauliVec (m i)) * embed j (1:Mat) := by
    change _ * (embed i (pauliVec (m i)) * embed j (pauliVec (m j))) = _
    rw [(embed_comm hij.symm _ _).mul_mul_mul_comm, embed_mul, embed_mul, p_sq (hm j)]
  rw [turn, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, hpair]
  simp only [obs, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    tr_pair hij, tr_mix (hm i), one_mul, tr_rho, tr_p_rho, ho]
  have he : Real.sin (2*(sgn (zval v m i j)*θ i j)) = sgn (zval v m i j)*Real.sin (2*θ i j) := by
    unfold sgn; split <;> simp
  rw [he]
  apply Complex.ext <;> simp <;> ring

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
variable {n : ℕ} {w θ : Fin n → Fin n → ℝ} {i j : Fin n} {v m : Fin n → V}

lemma obs_one (w θ : Fin n → Fin n → ℝ) (v : Fin n → V) (hm : ∀ i, m i ⬝ᵥ m i = 1) :
    obs (outState w θ v m) 1 = 1 := by
  have he : (circuit w θ v m)ᴴ * 1 * circuit w θ v m = 1 := by
    rw [circuit_turns]
    exact (act_list m hm _ (fun _ => false) (1 : Op n) (by simp) _).trans
      (by rw [one_mul]; apply List.prod_eq_one; intro e he; obtain ⟨a,_,rfl⟩ := List.mem_map.mp he; simp [selected, parity])
  rw [obs, outState, ← mul_assoc (1 : Op n), Matrix.trace_mul_cycle, ← mul_assoc, he, one_mul]
  simp [rho0, kA_trace, tr_rho]

lemma pair_embed (hij : i ≠ j) (a : Fin 3) :
    pauliOp (pairStr a.succ i j) = embed i (pauli1 a.succ) * embed j (pauli1 a.succ) := by
  unfold pauliOp embed
  rw [kA_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · simp [hki,hij,pairStr]
  by_cases hkj : k = j <;> simp [hki,hkj, hij.symm, pairStr, show pauli1 0 = 1 by simp [pauli1]]

lemma obs_add (ρ A B : Op n) : obs ρ (A+B) = obs ρ A + obs ρ B := by
  rw [obs,add_mul,Matrix.trace_add]; rfl
lemma obs_smul (ρ A : Op n) (x : ℂ) : obs ρ (x • A) = x * obs ρ A := by
  rw [obs,Matrix.smul_mul,Matrix.trace_smul]; rfl

lemma obs_edge (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (hθ : ∀ a b, θ a b = θ b a) (a : Fin 3) :
    obs (outState w θ v m) (pauliOp (pairStr a.succ i j)) =
    ((env w θ i j * env w θ j i * (v i a * v j a) + sgn (zval v m i j) * Real.sin (2*θ i j) *
      (env w θ i j * (((v i ⨯₃ m i) a) * m j a) + env w θ j i * (((v j ⨯₃ m j) a) * m i a)) : ℝ) : ℂ) := by
  have he (k : Fin n) : embed k (pauli1 a.succ) =
      embed k (pauliVec (res (m k) a)) + (m k a : ℂ) • P m k := by
    rw [p_res (m k), embed_add, embed_smul]; rfl
  have hbb : obs (outState w θ v m) (P m i * P m j) = 0 := by
    rw [P, P, obs_gen hw htf hij hwij hv hm ho hθ false false rfl rfl]
    simp [obs_pair hij, tr_p_rho,ho]
  have haa : obs (outState w θ v m) (embed i (pauliVec (res (m i) a)) *
      embed j (pauliVec (res (m j) a))) =
      ((env w θ i j * env w θ j i * (v i a * v j a) : ℝ) : ℂ) := by
    rw [obs_gen hw htf hij hwij hv hm ho hθ true true (anti_res (hm i) a) (anti_res (hm j) a)]
    simp [obs_pair hij, tr_res (ho i), tr_res (ho j)]
  have hz : zval v m j i = zval v m i j := amp_symm _ _ _ _
  rw [pair_embed hij, he i, he j, add_mul, mul_add, mul_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, obs_add, obs_add, obs_add, obs_smul,
      obs_smul, obs_smul, obs_smul, haa, hbb, obs_mix hw htf hij hwij hv hm ho hθ a,
      (show Commute (P m i) (embed j (pauliVec (res (m j) a))) from embed_comm hij _ _).eq,
      obs_mix hw htf hij.symm (by rw [hw.1]; exact hwij) hv hm ho hθ a, hz, hθ j i]
  push_cast
  ring

def mix (v m : Fin n → V) (i j : Fin n) := L (v i) (m i) (m j)
def factor (v m : Fin n → V) (i j : Fin n) := -(sgn (zval v m i j)*mix v m i j)

lemma energy_calc (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hm : ∀ i, m i ⬝ᵥ m i = 1)
    (ho : ∀ i, m i ⬝ᵥ v i = 0) (hθ : ∀ a b, θ a b = θ b a) :
    energy (hEdge i j) (outState w θ v m) =
      1/2 * (1 - env w θ i j * env w θ j i * (v i ⬝ᵥ v j)) +
      (1/2 * Real.sin (2*θ i j)) * (env w θ i j * factor v m i j + env w θ j i * factor v m j i) := by
  have hsub (ρ A B : Op n) : obs ρ (A-B) = obs ρ A - obs ρ B := by
    rw [obs,sub_mul,Matrix.trace_sub]; rfl
  have he := obs_edge hw htf hij hwij hv hm ho hθ
  have hz : zval v m j i = zval v m i j := amp_symm _ _ _ _
  change (obs _ (hEdge i j)).re = _
  rw [hEdge, obs_smul, hsub, hsub, hsub, obs_one _ _ _ hm,
    show (1 : Fin 4) = (0:Fin 3).succ by rfl, show (2:Fin 4) = (1:Fin 3).succ by rfl,
    show (3:Fin 4) = (2:Fin 3).succ by rfl, he, he, he]
  simp only [factor,mix,L,hz,vec3_dotProduct,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.one_im, Complex.sub_im]
  norm_num
  ring
end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory Set
open scoped Real
namespace QTri
variable {n : ℕ} {w θ : Fin n → Fin n → ℝ} {i j : Fin n} {v m : Fin n → V}

lemma sign_abs (z : ℂ) : sgn z * z.im = |z.im| := by
  simp only [sgn, Complex.arg_nonneg_iff, Complex.arg_lt_pi_iff]
  split
  next h => simp [abs_of_nonneg h.1]
  next h =>
    have hn : z.im ≤ 0 := le_of_not_gt (fun hp => h ⟨hp.le, Or.inr hp.ne'⟩)
    simp [abs_of_nonpos hn]

lemma sign_meas : Measurable sgn := by
  unfold sgn
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_le measurable_const Complex.measurable_arg).inter
    (measurableSet_lt Complex.measurable_arg measurable_const)

lemma dot_abs {x y : V} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) : |x ⬝ᵥ y| ≤ 1 := by
  have h := cross_dot_cross x y x y
  rw [hx,hy,dotProduct_comm y x] at h
  have hnn : 0 ≤ (x ⨯₃ y) ⬝ᵥ (x ⨯₃ y) := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma factor_meas (v : Fin n → V) (i j : Fin n) :
    Measurable (fun g => factor v (equator v g) i j) := by
  apply Measurable.neg
  refine (sign_meas.comp (amp_meas v i j)).mul ?_
  unfold mix L
  simp only [cross_apply, vec3_dotProduct]
  unfold equator QMCTriFree.Circuit.normalize dotProduct
  fun_prop

lemma factor_bdd (hv : ∀ k, v k ⬝ᵥ v k = 1) (hm : ∀ k, m k ⬝ᵥ m k = 1)
    (ho : ∀ k, m k ⬝ᵥ v k = 0) (i j : Fin n) :
    |factor v m i j| ≤ 1 := by
  have he : (v i ⨯₃ m i) ⬝ᵥ (v i ⨯₃ m i) = 1 := by rw [cross_dot_cross, ho, hv, hm]; ring
  unfold factor mix L sgn
  split <;> simpa using dot_abs he (hm j)

lemma factor_int (hv : ∀ k, v k ⬝ᵥ v k = 1) (i j : Fin n) :
    Integrable (fun g => factor v (equator v g) i j) (gaussG n) := by
  apply Integrable.mono' (integrable_const (1:ℝ)) (factor_meas _ _ _).aestronglyMeasurable
  filter_upwards [equator_unit hv] with g hg
  exact factor_bdd hv hg (equator_orth hv g) i j

lemma factor_swap (hv : ∀ k, v k ⬝ᵥ v k = 1) (hij : i ≠ j) :
    (∫ g, factor v (equator v g) i j ∂gaussG n) =
      ∫ g, factor v (equator v g) j i ∂gaussG n := by
  let t := fun k => if k = i then π/2 else if k = j then -(π/2) else 0
  have hi : t i = π/2 := by simp [t]
  have hj : t j = -(π/2) := by simp [t,hij.symm]
  have he (g : Fin n → V) :
      factor v (equator v (spin v t g)) i j = factor v (equator v g) j i := by
    have hz : zval v (equator v g) j i = zval v (equator v g) i j := amp_symm _ _ _ _
    rw [factor, factor, spin_amp hv, hz, hi, hj, add_neg_cancel, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul, mix, mix, L, L, spin_equator hv, spin_equator hv, hi, hj,
      tilt_cross (hv i) (equator_orth hv g i)]
    simp [tilt, dotProduct_comm _ (equator v g i)]
    rw [← cross_anticomm (v j) (equator v g j), dotProduct_neg, mul_neg]
  have hs := spin_preserve hv t
  calc
    _ = ∫ g, factor v (equator v g) i j ∂((gaussG n).map (spin v t)) := by rw [hs.map_eq]
    _ = _ := by rw [integral_map hs.measurable.aemeasurable (factor_meas _ _ _).aestronglyMeasurable]
                simp_rw [he]

lemma abs_sin_int : (∫ x in Ico 0 (2*π), |Real.sin x|) = 4 := by
  have h := (show Continuous (fun x => |Real.sin x|) by fun_prop)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable 0 π) (h.intervalIntegrable π (2*π))]
  have h1 : (∫ x in 0..π, |Real.sin x|) = ∫ x in 0..π, Real.sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  have h2 : (∫ x in π..2*π, |Real.sin x|) = ∫ x in π..2*π, -(Real.sin x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π ≤ 2*π)] at hx
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1) (by linarith [hx.2])
    rw [Real.sin_sub_pi] at hs
    exact abs_of_nonpos (neg_nonneg.mp hs)
  rw [h1, h2, intervalIntegral.integral_neg, integral_sin, integral_sin]
  norm_num


lemma factor_expect (hv : ∀ k, v k ⬝ᵥ v k = 1) (hij : i ≠ j) :
    (∫ g, factor v (equator v g) i j ∂gaussG n) = Eij v i j * (2/π) := by
  let f := fun g => factor v (equator v g) i j
  let f' := fun g => factor v (equator v g) j i
  let a := fun g => π - Complex.arg (zval v (equator v g) i j)
  have ha : Measurable a := measurable_const.sub (Complex.measurable_arg.comp (amp_meas v i j))
  have he : (fun g => f g + f' g) =ᵐ[gaussG n] fun g => 2*Eij v i j * |Real.sin (a g)| := by
    filter_upwards [equator_unit hv] with g hg
    let z := zval v (equator v g) i j
    have hz : zval v (equator v g) j i = z := amp_symm _ _ _ _
    have hn : ‖z‖ = Eij v i j := amp_norm (hv i) (hv j) (hg i) (hg j)
      (equator_orth hv g i) (equator_orth hv g j)
    have hi : z.im = -(mix v (equator v g) i j+mix v (equator v g) j i)/2 :=
      amp_im (equator_orth hv g i) (equator_orth hv g j)
    have h1 : Eij v i j * |Real.sin z.arg| = sgn z * z.im := by
      rw [← hn, ← abs_of_nonneg (norm_nonneg z), ← abs_mul, Complex.norm_mul_sin_arg, sign_abs]
    rw [hi] at h1
    unfold f f' factor a
    rw [Real.sin_pi_sub, hz]
    unfold z at *
    linarith
  have hint := integral_congr_ae he
  rw [integral_add (factor_int hv i j) (factor_int hv j i), ← factor_swap hv hij,
    integral_const_mul] at hint
  by_cases hne : v i = v j
  · have he0 : Eij v i j = 0 := by simp [Eij,hne,hv]
    rw [he0] at hint ⊢
    linarith
  have hh : (∫ g, |Real.sin (a g)| ∂gaussG n) = 2/π := by
    rw [← integral_map ha.aemeasurable (f := fun x => |Real.sin x|) (by fun_prop)]
    unfold a
    rw [lemma_11.2 v hv _ _ hij hne, integral_smul_measure, abs_sin_int, ENNReal.toReal_ofReal
      (by positivity), smul_eq_mul]
    ring
  rw [hh] at hint
  linarith

lemma abs_env (w θ : Fin n → Fin n → ℝ) (i j : Fin n) : |env w θ i j| ≤ 1 := by
  rw [env, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

lemma avg_exact (hw : IsWeightedGraph w) (htf : IsTriangleFree w) (hij : i ≠ j)
    (hwij : w i j ≠ 0) (hv : ∀ i, v i ⬝ᵥ v i = 1) (hθ : ∀ a b, θ a b = θ b a) :
    avgEdgeEnergy w θ v i j =
      1/2 * (1-env w θ i j * env w θ j i * (v i ⬝ᵥ v j)) +
      1/Real.pi * Real.sin (2*θ i j) * (env w θ i j + env w θ j i) * Eij v i j := by
  have he := Filter.Eventually.mono (equator_unit hv) (fun g hg =>
    energy_calc hw htf hij hwij hv hg (equator_orth hv g) hθ)
  have ha := (factor_int hv i j).const_mul (env w θ i j)
  have hb := (factor_int hv j i).const_mul (env w θ j i)
  have hab : Integrable (fun g => env w θ i j * factor v (equator v g) i j +
      env w θ j i * factor v (equator v g) j i) (gaussG n) := ha.add hb
  unfold avgEdgeEnergy
  rw [integral_congr_ae he, integral_add (integrable_const _) (hab.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_add ha hb, integral_const_mul, integral_const_mul,
    factor_expect hv hij, factor_expect hv hij.symm]
  have hh : Eij v j i = Eij v i j := by rw [Eij,Eij,dotProduct_comm]
  rw [hh]
  ring

end QTri

open MeasureTheory Matrix QMCTriFree.Circuit QTri

theorem solution {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : IsWeightedGraph w)
    (htf : IsTriangleFree w) (θ : Fin n → Fin n → ℝ) (hθ : ∀ k l, θ k l = θ l k)
    (v : Fin n → Fin 3 → ℝ) (hv : ∀ k, v k ⬝ᵥ v k = 1)
    (i j : Fin n) (hij : i ≠ j) (hwij : w i j ≠ 0) :
    Eij v i j *
        (1 / 2 + 1 / 2 * (∏ k ∈ (nbrs w i).erase j, Real.cos (2 * θ i k)) *
            (∏ l ∈ (nbrs w j).erase i, Real.cos (2 * θ l j)) +
          1 / Real.pi * Real.sin (2 * θ i j) *
            ((∏ k ∈ (nbrs w i).erase j, Real.cos (2 * θ i k)) +
              ∏ l ∈ (nbrs w j).erase i, Real.cos (2 * θ l j))) ≤
      avgEdgeEnergy w θ v i j := by
  have hh : (∏ l ∈ (nbrs w j).erase i, Real.cos (2 * θ l j)) = env w θ j i :=
    Finset.prod_congr rfl fun l _ => by rw [hθ l j]
  rw [hh, avg_exact hw htf hij hwij hv hθ]
  have ha : env w θ i j * env w θ j i ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_one₀ (abs_env _ _ _ _) (abs_nonneg _) (abs_env _ _ _ _))
  have hb := (abs_le.mp (dot_abs (hv i) (hv j))).1
  change Eij v i j * (1/2 + 1/2 * env w θ i j * env w θ j i +
      1/Real.pi * Real.sin (2 * θ i j) * (env w θ i j + env w θ j i)) ≤ _
  unfold Eij
  linarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1 + v i ⬝ᵥ v j by linarith)]
