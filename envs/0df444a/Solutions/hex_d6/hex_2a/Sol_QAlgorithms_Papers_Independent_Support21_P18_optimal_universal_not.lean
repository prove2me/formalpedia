-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.optimal_universal_not
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:10:53.644305+00:00
-- url     : https://prove2.me/submissions/12186fd9-83f7-46b4-a740-fbdb212215c5

import Theorems.hex_13.hex_57.Thm_QAlgorithms_Papers_Independent_Support21_P18_estimation_povm_normalized
import Definitions.hex_13.hex_19.Def_QAlgorithms_Papers_Independent_Support21_P18
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Support21.P18

open MeasureTheory Filter

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

namespace Anti
open Finset Matrix
abbrev Ket := EuclideanSpace ℂ (Fin 2)
variable {L : ℕ}
def orth (u v : Ket) : Prop :=
  ∀ p q : Bool, (∑ b : Bool, (if p then v else u) (bitIndex b) *
    conj ((if q then v else u) (bitIndex b))) = if p = q then 1 else 0

lemma basis (u : Ket) (hu : IsState u) : orth u (theta u) ∧ orth (theta u) u := by
  have h : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    have m := EuclideanSpace.norm_sq_eq u
    rw [show ‖u‖ = 1 from hu,one_pow,Fin.sum_univ_two] at m
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,
        Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← m,Complex.ofReal_one]
  constructor <;> intro p q <;> cases p <;> cases q <;>
    simp [theta,bitIndex] <;> first | (ring; done) | linear_combination h

lemma perp (u : Ket) (hu : IsState u) : pureDensity (theta u) = orthogonalDensity u := by
  have h := (basis u hu).1 false false
  simp [bitIndex] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pureDensity,theta,orthogonalDensity] <;>
    first | (ring; done) | linear_combination h

end Anti
namespace Moment
open Matrix MeasureTheory
open Anti
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def tau {I : Type} [Fintype I] (v w : EuclideanSpace ℂ I) :=
  ∑ i, v i * conj (w i)

lemma dot (N : ℕ) (v w : Ket) :
    tau (symmetricQubitKet N v) (symmetricQubitKet N w) = tau v w ^ N := by
  unfold tau
  rw [Fin.sum_univ_two,add_comm (v 0 * _),add_pow,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  let j := k.val
  have h : (Real.sqrt (N.choose j : ℝ) : ℂ)^2 = (N.choose j : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [symmetricQubitKet,map_mul,map_pow,Complex.conj_ofReal, mul_pow]
  linear_combination (v 0 ^ (N-j) * v 1 ^ j * conj (w 0) ^ (N-j) * conj (w 1) ^ j) * h

lemma norm (u : Ket) (hu : IsState u) : tau u u = 1 := by
  simpa [tau,bitIndex,Fin.sum_univ_two,add_comm] using (basis u hu).1 false false

lemma prodTr {I : Type} [Fintype I] (v w : EuclideanSpace ℂ I) :
    (pureDensity v * pureDensity w).trace = tau v w * tau w v := by
  simp only [pureDensity,Matrix.mul_apply,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,tau,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def W (N : ℕ) (u v : Ket) := estimationWeight N (pureDensity (symmetricQubitKet N u)) v

lemma weight (N : ℕ) (u v : Ket) :
    W N u v = ((N:ℂ)+1) * ((pureDensity u * pureDensity v).trace)^N := by
  rw [W,estimationWeight,estimationEffect,Matrix.smul_mul,trace_smul,smul_eq_mul,prodTr,
    prodTr,dot,dot,mul_comm (tau u v),mul_pow]
  push_cast
  rfl

lemma den {I : Type} [Fintype I] (v : EuclideanSpace ℂ I) (h : tau v v = 1) :
    IsDensityMatrix (pureDensity v) := by
  exact ⟨Matrix.posSemidef_vecMulVec_self_star v.ofLp,h⟩

lemma total (N : ℕ) (hn : 1 ≤ N) (u : Ket) (hu : IsState u) :
    (∫ v, W N u v ∂pureLaw) = 1 := by
  have H := (estimation_povm_normalized N hn).2.2.2.2.1 _
    (den (symmetricQubitKet N u) (by rw [dot,norm u hu,one_pow]))
  have realW (v : Ket) : W N u v = ((W N u v).re : ℂ) := by
    have h : tau v u = conj (tau u v) := by simp [tau,mul_comm]
    rw [weight,prodTr,h,Complex.mul_conj,← Complex.ofReal_pow,← Complex.ofReal_natCast,
      ← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,Complex.ofReal_re]
  convert (show (∫ v, ((W N u v).re:ℂ) ∂pureLaw) = 1 by
    rw [integral_complex_ofReal]; exact_mod_cast H.2.2.1) using 1
  exact integral_congr_ae (Filter.Eventually.of_forall realW)

lemma sandwich (u v : Ket) : pureDensity u * pureDensity v * pureDensity u =
    (pureDensity u * pureDensity v).trace • pureDensity u := by
  rw [prodTr]
  ext i j
  simp only [pureDensity,Matrix.mul_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,tau]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma idem (u : Ket) (hu : IsState u) : pureDensity u * pureDensity u = pureDensity u := by
  ext i j
  simp only [pureDensity,Matrix.mul_apply,Matrix.of_apply]
  conv_rhs => rw [← one_mul (u i * _),← norm u hu, tau,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

def R (u : Ket) := pureDensity u + pureDensity u - 1

lemma adj (u : Ket) : (R u)ᴴ = R u := by
  have e : (pureDensity u)ᴴ = pureDensity u := by
    ext; simp [pureDensity,← starRingEnd_apply,mul_comm]
  simp [R,e]

lemma unit (u : Ket) (hu : IsState u) : R u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change R u * (R u)ᴴ = 1
  rw [adj]
  simp only [R,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,idem u hu]
  abel

lemma rot (U : Mat) (v : Ket) : pureDensity (act U v) = U * pureDensity v * Uᴴ := by
  change _ = U * vecMulVec v.ofLp (star v.ofLp) * Uᴴ
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_conjTranspose,star_star]; rfl

lemma fix (u v : Ket) (hu : IsState u) (N : ℕ) : W N u (act (R u) v) = W N u v := by
  have h : pureDensity u * R u = pureDensity u := by simp [R,Matrix.mul_sub,Matrix.mul_add,idem u hu]
  have g : R u * pureDensity u = pureDensity u := by simp [R,Matrix.sub_mul,Matrix.add_mul,idem u hu]
  rw [weight,weight,rot,adj,← Matrix.mul_assoc,← Matrix.mul_assoc,h,trace_mul_cycle, g]

lemma pair (u v : Ket) (hu : IsState u) (hv : IsState v) :
    pureDensity v + pureDensity (act (R u) v) =
    ((2:ℂ)*(pureDensity u * pureDensity v).trace) • pureDensity u +
    ((2:ℂ)*(1-(pureDensity u * pureDensity v).trace)) • orthogonalDensity u := by
  have ht : (pureDensity (theta u) * pureDensity v).trace =
      1 - (pureDensity u * pureDensity v).trace := by
    rw [perp u hu,orthogonalDensity,Matrix.sub_mul,Matrix.one_mul,trace_sub,show (pureDensity v).trace = 1 from norm v hv]
  have h := sandwich (theta u) v
  rw [ht,perp u hu] at h
  rw [rot,adj,mul_smul,mul_smul,← sandwich,← h]
  unfold R orthogonalDensity
  simp only [two_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
  abel

abbrev G := Matrix.unitaryGroup (Fin 2) ℂ
def col (U : G) := act (U : Mat) (ket (0:Fin 2))
lemma usual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ket → E) (hf : Continuous f) :
    (∫ v, f v ∂pureLaw) = ∫ U : G, f (col U) ∂Schur.unitaryHaar 2 := by
  rw [pureLaw,QuditFidelity.haarPureStateLaw,integral_map
    (QuditFidelity.haarState_continuous 2 (by decide)).aemeasurable hf.aestronglyMeasurable]
  rfl

lemma inv (f : Ket → Mat) (hf : Continuous f) (V : G) :
    (∫ v, f (act (V : Mat) v) ∂pureLaw) = ∫ v, f v ∂pureLaw := by
  have hc : Continuous (fun v => f (act (V : Mat) v)) := by unfold act; fun_prop
  rw [usual _ hc, usual _ hf]
  have inst : (Schur.unitaryHaar 2).IsMulLeftInvariant := by unfold Schur.unitaryHaar; infer_instance
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := Schur.unitaryHaar 2) (fun g => f (col g)) V)
  apply integral_congr_ae
  filter_upwards with U
  change f (act _ (act _ _)) = f (act ((V : Mat) * (U : Mat)) (ket (0:Fin 2)))
  simp only [act,Matrix.mulVec_mulVec]

lemma aeUnit : ∀ᵐ v ∂pureLaw, IsState v := by
  apply (ae_map_mem_range _ (isCompact_range (QuditFidelity.haarState_continuous 2 (by decide))).measurableSet (Schur.unitaryHaar 2)).mono
  rintro _ ⟨U,rfl⟩
  rw [IsState,act_norm_of_mem_unitaryGroup U.property]
  simp [ket]

lemma integr (f : Ket → Mat) (hf : Continuous f) : Integrable f pureLaw := by
  have hc := hf.comp (QuditFidelity.haarState_continuous 2 (by decide))
  have hm : (Schur.unitaryHaar 2) Set.univ ≠ ⊤ := by
    have he : (Schur.unitaryHaar 2) Set.univ = 1 := Measure.haarMeasure_self
    rw [he]; simp
  have hi := hc.continuousOn.integrableOn_of_subset_isCompact isCompact_univ
    MeasurableSet.univ (Set.Subset.rfl) hm
  apply (integrable_map_measure hf.aestronglyMeasurable
    (QuditFidelity.haarState_continuous 2 (by decide)).measurable.aemeasurable).mpr
  simpa [IntegrableOn,Function.comp_def] using hi

def meas (N : ℕ) (u v : Ket) : Mat := W N u v • orthogonalDensity v
def ratio (N : ℕ) : ℂ := ((N:ℂ)+1)/(N+2)

lemma up (N : ℕ) (u v : Ket) :
    ratio N * W (N+1) u v = W N u v * (pureDensity u * pureDensity v).trace := by
  rw [weight,weight,ratio,pow_succ]
  push_cast
  have ne : (N:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < N+2 by omega).ne'
  rw [show (N:ℂ)+1+1 = N+2 by ring]
  field_simp

lemma pairing (N : ℕ) (u v : Ket) (hu : IsState u) (hv : IsState v) :
    meas N u v + meas N u (act (R u) v) =
      (2:ℂ) • (W N u v • pureDensity u) +
      ((2:ℂ)*ratio N) • (W (N+1) u v • (orthogonalDensity u - pureDensity u)) := by
  unfold meas
  rw [fix u v hu,← smul_add,orthogonalDensity,orthogonalDensity,
      show (1:Mat) - pureDensity v + (1 - pureDensity (act (R u) v)) =
        1 + 1 - (pureDensity v + pureDensity (act (R u) v)) by abel,
      pair u v hu hv,mul_smul (2:ℂ) (ratio N),smul_smul (ratio N),up]
  unfold orthogonalDensity
  module

lemma cont (N : ℕ) (u : Ket) : Continuous (W N u) := by
  simp_rw [show W N u = fun v => ((N:ℂ)+1) * (pureDensity u * pureDensity v).trace^N from
    funext (weight N u)]
  unfold pureDensity
  fun_prop

lemma result (N : ℕ) (hn : 1 ≤ N) (u : Ket) (hu : IsState u) :
    measurementNot N (pureDensity (symmetricQubitKet N u)) = complementOutput N u := by
  have hf : Continuous (meas N u) := by
    have h := cont N u
    unfold meas orthogonalDensity pureDensity
    fun_prop
  have hg : Continuous (fun v => meas N u (act (R u) v)) := by unfold act; fun_prop
  have h := integral_congr_ae (μ := pureLaw) (aeUnit.mono (fun v hv => pairing N u v hu hv))
  have hc := cont N u
  have hd := cont (N+1) u
  rw [integral_add (integr _ hf) (integr _ hg),inv _ hf ⟨R u,unit u hu⟩,
    integral_add (integr _ (by fun_prop)) (integr _ (by fun_prop)), integral_smul,integral_smul,
    integral_smul_const,integral_smul_const,total N hn u hu,total (N+1) (by omega) u hu,
    one_smul,one_smul] at h
  change (∫ v, meas N u v ∂pureLaw) = _
  apply_fun fun M : Mat => M + M
  · dsimp only
    rw [h]
    unfold complementOutput orthogonalDensity ratio
    have ne : (N:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < N+2 by omega).ne'
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp
    ring
  · intro x y hxy
    exact (show Function.Injective (fun x : Mat => (2:ℂ) • x) from smul_right_injective _ (by norm_num))
      (by simpa only [two_smul] using hxy)
end Moment
namespace Many
open Anti Moment Matrix
lemma error (N : ℕ) (hn : 1 ≤ N) : notError N (measurementNot N) = 1/((N:ℝ)+2) := by
  have h (u : Ket) (hu : IsState u) :
      effectProb (pureDensity u) (measurementNot N (pureDensity (symmetricQubitKet N u))) =
      1/((N:ℝ)+2) := by
    rw [result N hn u hu, effectProb,complementOutput,orthogonalDensity,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,idem u hu,sub_self,
      smul_zero,zero_add,trace_smul,show (pureDensity u).trace = 1 from Moment.norm u hu,
      smul_eq_mul,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_ofNat,
      ← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]
  have e : errorValues N (measurementNot N) = {1/((N:ℝ)+2)} := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩; exact h u hu
    · rintro (rfl : x = _)
      exact ⟨ket 0,by simp [IsState,ket],(h (ket 0) (by simp [IsState,ket])).symm⟩
  rw [notError,e,csSup_singleton]
end Many
namespace Ch
open scoped MatrixOrder
open Anti Moment Matrix
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
abbrev Sq (X : Type) := Matrix X X ℂ

def tp : Sq (A × B) →ₗ[ℂ] Sq A where
  toFun Z := Matrix.of fun i j => ∑ x : B, Z (j,x) (i,x)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

def read (X : Sq A) : Sq (A × B) →ₗ[ℂ] Sq B where
  toFun Z := Matrix.of fun x y => ∑ j : A, ∑ i : A, Z (i,x) (j,y) * X i j
  map_add' _ _ := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum,mul_assoc]

lemma channel (Z : Sq (A × B)) (hz : 0 ≤ Z) (ht : tp Z = 1) : IsChannel (fun X => read X Z) := by
  obtain ⟨W, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz
  let e := (Fintype.equivFin (A × B)).symm
  let E := fun k => Matrix.of fun x i => conj (W (e k) (i,x))
  have he (i j : A) (x y : B) : Z (i,x) (j,y) = ∑ k, E k x i * conj (E k y j) := by
    rw [hw,star_eq_conjTranspose,Matrix.mul_apply,← e.sum_comp]
    simp [E,← starRingEnd_apply]
  refine ⟨_,E,?_,?_⟩
  · rw [IsKrausFamily,← ht]
    ext i j
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,tp,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.of_apply,he]
    rw [Finset.sum_comm]
    simp [mul_comm,← starRingEnd_apply]
  · intro X
    ext x y
    change (∑ j : A, ∑ i : A, Z (i,x) (j,y) * X i j) = _
    simp only [krausApply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,he,Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (Fintype.card (A × B)))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [← starRingEnd_apply]; ring

def prodK (D : Sq A) (Y : Sq B) := Matrix.kronecker Dᵀ Y

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
lemma prodTP (D : Sq A) (Y : Sq B) (h : Y.trace = 1) : tp (prodK D Y) = D := by
  ext i j
  change (∑ x, D i j * Y x x) = D i j
  rw [← Finset.mul_sum,show ∑ x, Y x x = 1 from h,mul_one]

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma prodRead (D : Sq A) (Y : Sq B) (X : Sq A) :
    read X (prodK D Y) = (D*X).trace • Y := by
  ext x y
  change (∑ j, ∑ i, D j i * Y x y * X i j) = (∑ j, ∑ i, D j i * X i j) * Y x y
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Ch
namespace Ch
open scoped MatrixOrder
open Anti Moment Matrix
lemma singleDen (v : Ket) (hv : IsState v) : IsDensityMatrix (orthogonalDensity v) := by
  rw [← perp v hv]
  apply den
  simpa [tau,bitIndex,Fin.sum_univ_two,add_comm] using (basis v hv).2 false false
def singleKernel (N : ℕ) (v : Ket) := prodK (estimationEffect N v) (orthogonalDensity v)

lemma singleValid (N : ℕ) (hn : 1 ≤ N) : IsChannel (measurementNot N) := by
  let Z := ∫ v, singleKernel N v ∂pureLaw
  have hc : Continuous (singleKernel N) := by
    apply continuous_matrix
    intro x y
    simp only [singleKernel,prodK,Matrix.kroneckerMap_apply,Matrix.kronecker,Matrix.transpose_apply,
      estimationEffect,Matrix.smul_apply,
      orthogonalDensity,Matrix.sub_apply,
      pureDensity,Matrix.of_apply,symmetricQubitKet]
    fun_prop
  have hi : Integrable (singleKernel N) pureLaw := by
    have h := hc.comp (QuditFidelity.haarState_continuous 2 (by decide))
    have hm : (Schur.unitaryHaar 2) Set.univ ≠ ⊤ := by
      have he : (Schur.unitaryHaar 2) Set.univ = 1 := Measure.haarMeasure_self
      rw [he]; simp
    have hh := h.continuousOn.integrableOn_of_subset_isCompact isCompact_univ
      MeasurableSet.univ (Set.Subset.rfl) hm
    apply (integrable_map_measure hc.aestronglyMeasurable
      (QuditFidelity.haarState_continuous 2 (by decide)).measurable.aemeasurable).mpr
    simpa [IntegrableOn,Function.comp_def] using hh
  have h := (estimation_povm_normalized N hn).2.2
  have hz : 0 ≤ Z := by
    apply integral_nonneg_of_ae
    filter_upwards [aeUnit] with v hv
    exact ((h.1 v).transpose.kronecker (singleDen v hv).1).nonneg
  have ht : tp Z = 1 := by
    change tp.toContinuousLinearMap (∫ v, singleKernel N v ∂pureLaw) = 1
    rw [← ContinuousLinearMap.integral_comp_comm _ hi,← h.2.1]
    apply integral_congr_ae
    filter_upwards [aeUnit] with v hv
    exact prodTP _ _ (singleDen v hv).2
  have hr : measurementNot N = (fun X => read X Z) := by
    funext X
    change _ = (read X).toContinuousLinearMap (∫ v, singleKernel N v ∂pureLaw)
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    exact integral_congr_ae (Eventually.of_forall fun v => (prodRead _ _ X).symm)
  rw [hr]
  exact channel Z hz ht
end Ch
namespace Minimax
open Anti Moment Matrix Ch
variable {N : ℕ}
abbrev B := SymmetricBasis
abbrev P (N : ℕ) := Fin 2 × B N
abbrev K (N : ℕ) := Matrix (Fin 2) (B N) ℂ
def ix (x : Fin 2) (i : B N) : B (N+1) := ⟨i.val+x.val,by unfold B SymmetricBasis at *; omega⟩
def dual (p : P N) : B (N+1) := ⟨p.2.val+(1-p.1.val), by
  have := p.2.isLt
  change p.2.val < N + 1 at this
  change _ < N+1+1
  omega⟩
def w (x : Fin 2) (i : B N) := if x=0 then N-i.val else i.val
def rt (n : ℕ) := (Real.sqrt (n:ℝ) : ℂ)
lemma rt_sq (n : ℕ) : rt n * rt n = n := by
  simp [rt,← Complex.ofReal_mul,Real.mul_self_sqrt]
lemma rt_mul (n k : ℕ) : rt n * rt k = rt (n*k) := by
  simp [rt,Real.sqrt_mul]
lemma raiseKet (x : Fin 2) (i : B N) (u : Ket) :
    rt (N+1) * (u x * symmetricQubitKet N u i) =
    rt (w x i + 1) * symmetricQubitKet (N+1) u (ix x i) := by
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  have e : rt (N+1) * rt (N.choose i.val) =
      rt (w x i+1) * rt ((N+1).choose (ix x i).val) := by
    rw [rt_mul,rt_mul]
    congr 1
    fin_cases x
    · simp only [w,ix,Fin.zero_eta,add_zero,if_true]
      rw [Nat.mul_comm, Nat.choose_mul_succ_eq,show N+1-i.val = N-i.val+1 by omega,Nat.mul_comm]
    · simp [w,ix,Nat.add_one_mul_choose_eq]
      exact Nat.mul_comm _ _
  change rt _ * (u x * (rt _ * u 0 ^ (N-i.val) * u 1 ^ i.val)) =
    rt _ * (rt _ * u 0 ^ (N+1-(ix x i).val) * u 1 ^ (ix x i).val)
  rw [show rt (N+1) * (u x * (rt (N.choose i.val) * u 0 ^ (N-i.val) * u 1 ^ i.val)) =
    rt (N+1) * rt (N.choose i.val) * u x * u 0 ^ (N-i.val) * u 1 ^ i.val by ring,e]
  fin_cases x <;> simp [ix,show N+1-i.val=N-i.val+1 by omega,pow_succ] <;> ring

def liftM (N : ℕ) : Sq (B (N+1)) →ₗ[ℂ] Sq (P N) where
  toFun X := Matrix.of fun p q =>
    rt (w q.1 p.2 + 1) * rt (w p.1 q.2 + 1) * X (ix q.1 p.2) (ix p.1 q.2)
  map_add' X Y := by ext; simp [mul_add]
  map_smul' a X := by ext; simp; ring

def D (N : ℕ) : Matrix (P N) (B (N+1)) ℂ :=
  Matrix.of fun p r => if r = dual p then rt (w p.1 p.2) else 0

lemma adjrt (n : ℕ) : star (rt n) = rt n := by simp [rt,← starRingEnd_apply]

lemma gram (p q : P N) : (D N * (D N)ᴴ) p q =
    if dual p = dual q then rt (w p.1 p.2) * rt (w q.1 q.2) else 0 := by
  simp [Matrix.mul_apply,D,ite_mul,rt,apply_ite]
  split <;> grind

lemma liftOne (N : ℕ) : liftM N 1 = 1 + D N * (D N)ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.add_apply,gram]
  simp only [liftM,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.one_apply]
  have eq : ix y i = ix x j ↔ dual (x,i) = dual (y,j) := by
    simp only [Fin.ext_iff,ix,dual]
    omega
  simp only [← eq]
  by_cases h : ix y i = ix x j
  · rw [if_pos h,if_pos h,mul_one]
    have h' : i.val+y.val=j.val+x.val := congrArg Fin.val h
    by_cases he : x=y
    · subst y
      have hi : i=j := Fin.ext (by omega)
      subst j
      rw [if_pos rfl,rt_sq,rt_sq,Nat.cast_add,Nat.cast_one,add_comm]
    · rw [if_neg (by simp [he]),zero_add]
      fin_cases x <;> fin_cases y <;> simp [w] at he h' ⊢
      all_goals
        have hi : i.val < N+1 := i.isLt
        have hj : j.val < N+1 := j.isLt
        rw [mul_comm]
        congr 2 <;> omega
  · have ne : (x,i) ≠ (y,j) := by rintro e; cases e; exact h rfl
    rw [if_neg h,if_neg h,if_neg ne,mul_zero,add_zero]

def Gm (N : ℕ) (v : Ket) : Sq (P N) :=
  prodK (pureDensity v) (pureDensity (symmetricQubitKet N v))
def c (N : ℕ) : ℂ := ((N:ℂ)+1)*(N+2)

lemma liftEffect (N : ℕ) (v : Ket) :
    liftM N (estimationEffect (N+1) v) = c N • Gm N v := by
  ext ⟨x,i⟩ ⟨y,j⟩
  let u := symmetricQubitKet N v
  let z := symmetricQubitKet (N+1) v
  change rt (w y i+1) * rt (w x j+1) * (((↑(N+1+1:ℕ):ℂ)) * (z (ix y i) * conj (z (ix x j)))) =
    c N * (v y * conj (v x) * (u i * conj (u j)))
  have a : rt (w y i+1) * z (ix y i) = rt (N+1) * (v y * u i) := (raiseKet y i v).symm
  have b : rt (w x j+1) * conj (z (ix x j)) = rt (N+1) * (conj (v x) * conj (u j)) := by
    simpa only [map_mul,starRingEnd_apply,adjrt] using congrArg (starRingEnd ℂ) (raiseKet x j v).symm
  calc
    _ = (↑(N+1+1:ℕ):ℂ) * (rt (w y i+1)*z (ix y i)) * (rt (w x j+1)*conj (z (ix x j))) := by ring
    _ = _ := by
      rw [a,b,c,show (N:ℂ)+1 = rt (N+1)*rt (N+1) by rw [rt_sq];simp]
      push_cast
      ring
def vec (E : K N) (p : P N) := conj (E p.1 p.2)
def ev (E : K N) : Sq (P N) →ₗ[ℂ] ℂ where
  toFun Z := star (vec E) ⬝ᵥ Z *ᵥ vec E
  map_add' A B := by rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' a A := by rw [Matrix.smul_mulVec,dotProduct_smul]; rfl

lemma evOne (E : K N) : ev E 1 = (Eᴴ*E).trace := by
  change star (vec E) ⬝ᵥ (1 : Sq (P N)) *ᵥ vec E = _
  rw [Matrix.one_mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp [vec,Matrix.trace,Matrix.mul_apply,mul_comm]

lemma evG (E : K N) (v : Ket) : ev E (Gm N v) =
    (pureDensity v * (E * pureDensity (symmetricQubitKet N v) * Eᴴ)).trace := by
  rw [Matrix.trace_mul_comm]
  change star (vec E) ⬝ᵥ (Gm N v) *ᵥ vec E = _
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,vec,starRingEnd_apply,star_star,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Gm,prodK,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {m : ℕ}
def test (E : Fin m → K N) : Sq (B (N+1)) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((((∑ k, ev (E k)).comp (liftM N)).toContinuousLinearMap).restrictScalars ℝ)

lemma testOne (E : Fin m → K N) (he : IsKrausFamily E) :
    (N:ℝ)+1 ≤ test E 1 := by
  change _ ≤ ((∑ k, ev (E k)) (liftM N 1)).re
  rw [liftOne,map_add,LinearMap.sum_apply,LinearMap.sum_apply]
  simp_rw [evOne]
  rw [← Matrix.trace_sum,show ∑ k, (E k)ᴴ * E k = 1 from he,Complex.add_re,
    Matrix.trace_one]
  have h : 0 ≤ ∑ k, ev (E k) (D N * (D N)ᴴ) := Finset.sum_nonneg fun k _ =>
    (Matrix.posSemidef_self_mul_conjTranspose (D N)).dotProduct_mulVec_nonneg (vec (E k))
  have h' := (Complex.nonneg_iff.mp h).1
  simpa [B,SymmetricBasis] using add_le_add_right h' ((N:ℝ)+1)

lemma testEff (E : Fin m → K N) (v : Ket) :
    test E (estimationEffect (N+1) v) =
    ((N:ℝ)+1)*(N+2) * effectProb (pureDensity v) (krausApply E (pureDensity (symmetricQubitKet N v))) := by
  change ((∑ k, ev (E k)) (liftM N (estimationEffect (N+1) v))).re = _
  rw [liftEffect,map_smul,LinearMap.sum_apply,effectProb,krausApply,Finset.mul_sum,Matrix.trace_sum]
  simp_rw [evG]
  simp [smul_eq_mul,c,Complex.mul_re]

theorem lower (N : ℕ) (T : Superop (SymmetricBasis N) (Fin 2)) (ht : IsChannel T) :
    BddAbove (errorValues N T) ∧ (errorValues N T).Nonempty ∧
    1 / ((N:ℝ)+2) ≤ notError N T := by
  obtain ⟨m,E,he,hE⟩ := ht
  have e : T = krausApply E := funext hE
  subst T
  let d := ((N:ℝ)+1)*(N+2)
  have hd : 0 < d := by unfold d; positivity
  have hc : Continuous (estimationEffect (N+1)) := by
    apply continuous_matrix
    intro x y
    simp only [estimationEffect,Matrix.smul_apply,pureDensity,Matrix.of_apply,symmetricQubitKet]
    fun_prop
  let f := fun v => test E (estimationEffect (N+1) v) / d
  have hf : Continuous f := (Continuous.comp (test E).continuous hc).div_const _
  have hb : BddAbove (errorValues N (krausApply E)) := by
    apply ((isCompact_sphere (0 : Ket) 1).image hf).bddAbove.mono
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v,by simpa [Metric.mem_sphere,IsState] using hv,?_⟩
    unfold f
    rw [testEff,mul_div_cancel_left₀ _ hd.ne']
  refine ⟨hb,⟨_,ket 0,by simp [IsState,ket],rfl⟩,?_⟩
  have : IsProbabilityMeasure pureLaw := ⟨QuditFidelity.haarPureStateLaw_univ 2 (by decide)⟩
  have hp := (estimation_povm_normalized (N+1) (by omega)).2
  have h : (N:ℝ)+1 ≤ d * notError N (krausApply E) := by
    calc
      _ ≤ test E 1 := testOne E he
      _ = ∫ v, test E (estimationEffect (N+1) v) ∂pureLaw := by
        rw [ContinuousLinearMap.integral_comp_comm _ hp.1,hp.2.2.1]
      _ ≤ ∫ _ : Ket, d * notError N (krausApply E) ∂pureLaw := by
        apply integral_mono_ae ((test E).integrable_comp hp.1) (integrable_const _)
        filter_upwards [aeUnit] with v hv
        rw [testEff]
        exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨v,hv,rfl⟩) hd.le
      _ = _ := by simp
  apply (div_le_iff₀ (by positivity : (0:ℝ)<N+2)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<N+1)
  unfold d at h
  linarith
end Minimax

theorem solution (N : ℕ) (hN : 1 ≤ N) :
    IsChannel (measurementNot N) ∧
    notError N (measurementNot N) = 1 / ((N : ℝ) + 2) ∧
    (∀ T : Superop (SymmetricBasis N) (Fin 2), IsChannel T →
      BddAbove (errorValues N T) ∧ (errorValues N T).Nonempty ∧
      1 / ((N : ℝ) + 2) ≤ notError N T) ∧
    1 - notError N (measurementNot N) = ((N : ℝ) + 1) / (N + 2) := by
  refine ⟨Ch.singleValid N hN,Many.error N hN,Minimax.lower N,?_⟩
  rw [Many.error N hN]
  field_simp
  ring

end
