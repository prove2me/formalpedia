-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.measurement_output
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T14:49:59.055734+00:00
-- url     : https://prove2.me/submissions/88263ce6-432e-43e2-afba-471a723de0dc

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

def tile (u v : Ket) (S : Finset (Fin L)) (i : Fin L) := if i ∈ S then v else u
def word (u v : Ket) (S : Finset (Fin L)) (x : Qubits L) :=
  ∏ i, tile u v S i (bitIndex (x i))

lemma localInner {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) (i : Fin L) :
    (∑ b, tile u v S i (bitIndex b) * conj (tile u v T i (bitIndex b))) =
      if (i ∈ S ↔ i ∈ T) then 1 else 0 := by
  simpa [tile] using o (decide (i ∈ S)) (decide (i ∈ T))

lemma innerWord {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) :
    (∑ x, word u v S x * conj (word u v T x)) = if S = T then 1 else 0 := by
  simp only [word, map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool)
    (fun i b => tile u v S i (bitIndex b) * conj (tile u v T i (bitIndex b)))]
  simp only [localInner o]
  split_ifs with e
  · simp [e]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext e)
    exact prod_eq_zero (mem_univ i) (if_neg hi)


lemma oneSite {u v : Ket} (o : orth u v) (S T : Finset (Fin L)) (h : S.card = T.card)
    (i : Fin L) (a b : Fin 2) :
    (∑ x, if bitIndex (x i) = a then word u v S x *
        conj (word u v T (Function.update x i (decide (b = 1)))) else 0) =
    if S = T then pureDensity (tile u v S i) a b else 0 := by
  let f := fun k d => if k = i then
      (if bitIndex d = a then tile u v S i a * conj (tile u v T i b) else 0)
    else tile u v S k (bitIndex d) * conj (tile u v T k (bitIndex d))
  have hb : bitIndex (decide (b = 1)) = b := by fin_cases b <;> decide
  have hx (x : Qubits L) : (if bitIndex (x i) = a then word u v S x *
      conj (word u v T (Function.update x i (decide (b = 1)))) else 0) = ∏ k, f k (x k) := by
    by_cases ha : bitIndex (x i) = a
    · rw [if_pos ha,word,word,map_prod,← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst k; simp [f,hb,ha]
      · simp [f,hk]
    · rw [if_neg ha]
      exact (prod_eq_zero (mem_univ i) (by simp [f,ha])).symm
  simp_rw [hx]
  rw [← Fintype.prod_sum (κ := fun _ : Fin L => Bool) f]
  by_cases he : S = T
  · subst T
    rw [if_pos rfl,prod_eq_single i]
    · fin_cases a <;> simp [f,bitIndex,pureDensity]
    · intro k _ hk
      simpa [f,hk] using localInner o S S k
    · simp
  · rw [if_neg he]
    have hw : ∃ k, k ≠ i ∧ ¬ (k ∈ S ↔ k ∈ T) := by
      by_contra! H
      apply he
      by_cases hi : i ∈ T
      · apply Finset.eq_of_subset_of_card_le _ h.ge
        intro k hk
        by_cases hki : k = i
        · exact hki.symm ▸ hi
        · exact (H k hki).mp hk
      · symm
        apply Finset.eq_of_subset_of_card_le _ h.le
        intro k hk
        exact (H k (by rintro rfl; contradiction)).mpr hk
    obtain ⟨k,hk,hn⟩ := hw
    apply prod_eq_zero (mem_univ k)
    simpa only [f,if_neg hk,if_neg hn] using localInner o S T k

lemma perp (u : Ket) (hu : IsState u) : pureDensity (theta u) = orthogonalDensity u := by
  have h := (basis u hu).1 false false
  simp [bitIndex] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pureDensity,theta,orthogonalDensity] <;>
    first | (ring; done) | linear_combination h

theorem score (N : ℕ) (u : Ket) (hu : IsState u) :
    effectProb (orthogonalDensity u) (complementOutput N u) = ((N:ℝ)+1)/(N+2) := by
  have e := (basis u hu).2 false false
  let v := theta u
  have hv : ∑ k, v k * conj (v k) = 1 := by simpa [v,Fin.sum_univ_two,bitIndex,add_comm] using e
  have hh : pureDensity v * pureDensity v = pureDensity v := by
    ext a b
    simp only [pureDensity,Matrix.mul_apply,Matrix.of_apply]
    calc
      _ = v a * conj (v b) * ∑ k, v k * conj (v k) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hv,mul_one]
  have htr : (pureDensity v).trace = 1 := hv
  rw [effectProb,complementOutput,← perp u hu,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,hh,trace_add,trace_smul,trace_smul,htr,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← add_div,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_ofNat,
    ← Complex.ofReal_add,← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]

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
variable {M N : ℕ}

def site (i : Fin M) : Matrix (Qubits M) (Qubits M) ℂ →ₗ[ℂ] Mat where
  toFun X := siteReduction X i
  map_add' X Y := by ext a b; simp [siteReduction,ite_add_zero,Finset.sum_add_distrib]
  map_smul' c X := by ext a b; simp [siteReduction,Finset.mul_sum,mul_ite]

lemma one (u : Ket) (hu : IsState u) (i : Fin M) :
    siteReduction (qubitOperatorPower M (orthogonalDensity u)) i = orthogonalDensity u := by
  rw [← perp u hu]
  have hw (x : Qubits M) : word (theta u) u ∅ x = ∏ k, theta u (bitIndex (x k)) := by
    simp [word,tile]
  ext a b
  have h := oneSite (basis u hu).2 ∅ ∅ rfl i a b
  simpa only [hw,if_true, tile,Finset.notMem_empty,if_false,qubitOperatorPower,
    QAlgorithms.Papers.Independent.Information100.P63.tensorPower,Matrix.submatrix_apply,
    siteReduction,pureDensity,Matrix.of_apply,map_prod,Finset.prod_mul_distrib] using h

lemma reduce (u : Ket) (i : Fin M) :
    siteReduction (measurementMany N M (pureDensity (symmetricQubitKet N u))) i =
    measurementNot N (pureDensity (symmetricQubitKet N u)) := by
  let f := fun v => W N u v • qubitOperatorPower M (orthogonalDensity v)
  have hf : Continuous f := by
    have h := cont N u
    unfold f
    apply h.smul
    apply continuous_matrix
    intro x y
    simp only [qubitOperatorPower,Matrix.submatrix_apply,
      QAlgorithms.Papers.Independent.Information100.P63.tensorPower,orthogonalDensity,Matrix.sub_apply,
      pureDensity,Matrix.of_apply]
    fun_prop
  have hi : Integrable f pureLaw := by
    have hc := hf.comp (QuditFidelity.haarState_continuous 2 (by decide))
    have hm : (Schur.unitaryHaar 2) Set.univ ≠ ⊤ := by
      have he : (Schur.unitaryHaar 2) Set.univ = 1 := Measure.haarMeasure_self
      rw [he]; simp
    have hh := hc.continuousOn.integrableOn_of_subset_isCompact isCompact_univ
      MeasurableSet.univ (Set.Subset.rfl) hm
    apply (integrable_map_measure hf.aestronglyMeasurable
      (QuditFidelity.haarState_continuous 2 (by decide)).measurable.aemeasurable).mpr
    simpa [IntegrableOn,Function.comp_def] using hh
  change (site i).toContinuousLinearMap (∫ v, f v ∂pureLaw) = ∫ v, meas N u v ∂pureLaw
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  apply integral_congr_ae
  filter_upwards [aeUnit] with v hv
  change site i (W N u v • _) = _
  rw [map_smul]
  exact congrArg (fun A => W N u v • A) (one v hv i)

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

variable {N M : ℕ}
lemma power (v : Ket) (hv : IsState v) :
    IsDensityMatrix (qubitOperatorPower M (orthogonalDensity v)) := by
  rw [← perp v hv]
  have h : qubitOperatorPower M (pureDensity (theta v)) = pureDensity (physicalPower M (theta v)) := by
    ext
    simp [qubitOperatorPower,physicalPower,pureDensity,Finset.prod_mul_distrib,
      QAlgorithms.Papers.Independent.Information100.P63.tensorPower]
  rw [h]
  apply den
  have e := (basis v hv).2 false false
  simp only [Bool.false_eq_true,if_false,if_true] at e
  unfold tau
  simp only [physicalPower,map_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin M => Bool) (fun _ b => theta v (bitIndex b) * conj (theta v (bitIndex b)))]
  simp only [e,Finset.prod_const_one]

def kernel (N M : ℕ) (v : Ket) := prodK (estimationEffect N v) (qubitOperatorPower M (orthogonalDensity v))

lemma valid (N M : ℕ) (hn : 1 ≤ N) : IsChannel (measurementMany N M) := by
  let Z := ∫ v, kernel N M v ∂pureLaw
  have hc : Continuous (kernel N M) := by
    apply continuous_matrix
    intro x y
    simp only [kernel,prodK,Matrix.kroneckerMap_apply,Matrix.kronecker,Matrix.transpose_apply,
      estimationEffect,Matrix.smul_apply,qubitOperatorPower,Matrix.submatrix_apply,
      QAlgorithms.Papers.Independent.Information100.P63.tensorPower,orthogonalDensity,Matrix.sub_apply,
      pureDensity,Matrix.of_apply,symmetricQubitKet]
    fun_prop
  have hi : Integrable (kernel N M) pureLaw := by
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
    exact ((h.1 v).transpose.kronecker (power (M := M) v hv).1).nonneg
  have ht : tp Z = 1 := by
    change tp.toContinuousLinearMap (∫ v, kernel N M v ∂pureLaw) = 1
    rw [← ContinuousLinearMap.integral_comp_comm _ hi,← h.2.1]
    apply integral_congr_ae
    filter_upwards [aeUnit] with v hv
    exact prodTP _ _ (power v hv).2
  have hr : measurementMany N M = (fun X => read X Z) := by
    funext X
    change _ = (read X).toContinuousLinearMap (∫ v, kernel N M v ∂pureLaw)
    rw [← ContinuousLinearMap.integral_comp_comm _ hi]
    exact integral_congr_ae (Eventually.of_forall fun v => (prodRead _ _ X).symm)
  rw [hr]
  exact channel Z hz ht
end Ch

theorem solution (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) :
    IsChannel (measurementMany N M) ∧
    notError N (measurementNot N) = 1 / ((N : ℝ) + 2) ∧
    (∀ psi : EuclideanSpace ℂ (Fin 2), IsState psi →
      measurementNot N (pureDensity (symmetricQubitKet N psi)) = complementOutput N psi ∧
      ∀ i : Fin M,
        siteReduction (measurementMany N M (pureDensity (symmetricQubitKet N psi))) i =
          complementOutput N psi ∧
        effectProb (orthogonalDensity psi)
          (siteReduction (measurementMany N M (pureDensity (symmetricQubitKet N psi))) i) =
          ((N : ℝ) + 1) / (N + 2)) ∧
    ((N : ℝ) + 1) / (N + 2) < 1 ∧
    (∀ psi : EuclideanSpace ℂ (Fin 2), IsState psi →
      Tendsto (fun n : ℕ => complementOutput n psi) atTop (nhds (orthogonalDensity psi))) := by
  refine ⟨Ch.valid N M hN, Many.error N hN, ?_, ?_, ?_⟩
  · intro u hu
    refine ⟨Moment.result N hN u hu, fun i => ?_⟩
    rw [Many.reduce u i,Moment.result N hN u hu,Anti.score N u hu]
    exact ⟨rfl,rfl⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · intro u hu
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
        tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ht
    have hc : Tendsto (fun n : ℕ => (1:ℂ)/((n:ℂ)+2)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h0
    have hh : Tendsto (fun n : ℕ => (n:ℂ)/((n:ℂ)+2)) atTop (nhds 1) := by
      have eq (n : ℕ) : (n:ℂ)/((n:ℂ)+2) = 1-2*(1/((n:ℂ)+2)) := by
        have ne : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < n+2 by omega).ne'
        field_simp
        ring
      simp_rw [eq]
      simpa using (tendsto_const_nhds (x := (1:ℂ))).sub (hc.const_mul 2)
    simpa [complementOutput] using (hh.smul (tendsto_const_nhds (x := orthogonalDensity u))).add
      (hc.smul (tendsto_const_nhds (x := (1:Moment.Mat))))

end
