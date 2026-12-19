-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.quantum_complement_marginals
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T14:45:55.729875+00:00
-- url     : https://prove2.me/submissions/97907ec9-6fd4-4bdd-9999-6120bee2cb9a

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

def D (L j : ℕ) := powersetCard j (univ : Finset (Fin L))
def w (L j : ℕ) : ℂ := (Real.sqrt (Nat.choose L j : ℝ) : ℂ)⁻¹

lemma expand (u v : Ket) (j : ℕ) (x : Qubits L) :
    braceKet L j u v x = w L j * ∑ S ∈ D L j, word u v S x := by
  have hf : D L j = univ.filter (fun S : Finset (Fin L) => S.card = j) := by
    ext; simp [D]
  rw [hf,sum_filter]
  have h (S : Finset (Fin L)) (i : Fin L) : tile u v S i (bitIndex (x i)) = if i ∈ S then v (bitIndex (x i)) else u (bitIndex (x i)) := by unfold tile; split <;> rfl
  simp only [braceKet,word,w,h]

lemma normw (j : ℕ) (hj : j ≤ L) : w L j * conj (w L j) * (D L j).card = 1 := by
  have hp : 0 < (L.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  simp only [D,card_powersetCard,card_univ,Fintype.card_fin,w,map_inv₀,Complex.conj_ofReal]
  rw [← mul_inv,← sq,← Complex.ofReal_pow,Real.sq_sqrt hp.le,Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast Nat.choose_pos hj |>.ne')]
lemma con {I J X : Type} [Fintype X] (s : Finset I) (t : Finset J)
    (a b : ℂ) (f : I → X → ℂ) (g : J → X → ℂ) :
    (∑ x, (a * ∑ i ∈ s, f i x) * conj (b * ∑ j ∈ t, g j x)) =
    a * conj b * ∑ i ∈ s, ∑ j ∈ t, ∑ x, f i x * conj (g j x) := by
  simp only [map_mul,map_sum]
  rw [show (∑ x, a * (∑ i ∈ s, f i x) * (conj b * ∑ j ∈ t, conj (g j x))) =
    a * conj b * ∑ x, (∑ i ∈ s, f i x) * (∑ j ∈ t, conj (g j x)) by
      rw [Finset.mul_sum]; exact sum_congr rfl fun x _ => by ring]
  congr 1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

lemma braket {u v : Ket} (o : orth u v) {j k : ℕ} (hj : j ≤ L) :
    (∑ x, braceKet L j u v x * conj (braceKet L k u v x)) = if j = k then 1 else 0 := by
  simp only [expand]
  rw [con (D L j) (D L k) _ _ (word u v) (word u v)]
  simp only [innerWord o]
  split_ifs with e
  · subst k
    rw [show (∑ i ∈ D L j, ∑ t ∈ D L j, if i = t then (1:ℂ) else 0) = (D L j).card by
      simp [sum_ite_eq]]
    exact normw j hj
  · have hd : ∀ i ∈ D L j, i ∉ D L k := by simp [D]; grind
    simp [sum_ite_eq]
    exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr hd))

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

lemma average (u v : Ket) (i : Fin L) (a b : Fin 2) {j : ℕ} (hj : j ≤ L) :
    w L j * conj (w L j) * ∑ S ∈ D L j, pureDensity (tile u v S i) a b =
      pureDensity v a b + ((L:ℂ) - j) / L * (pureDensity u a b - pureDensity v a b) := by
  have hL : 0 < L := Nat.zero_lt_of_lt i.isLt
  have hf : (D L j).filter (fun S => i ∉ S) = (univ.erase i).powersetCard j := by
    ext S
    simp [D,Finset.subset_iff]
    grind
  have ec : ((D L j).filter (fun S => i ∉ S)).card = (L-1).choose j := by
    rw [hf,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hh : ((L-1).choose j : ℂ) * L = ((D L j).card:ℂ) * ((L:ℂ) - j) := by
    simp only [D,card_powersetCard,card_univ,Fintype.card_fin,← Nat.cast_sub hj]
    exact_mod_cast (show (L-1).choose j * L = L.choose j * (L-j) by
      simpa [Nat.sub_add_cancel hL] using Nat.choose_mul_succ_eq (L-1) j)
  have hq : w L j * conj (w L j) * ((L-1).choose j : ℂ) = ((L:ℂ)-j)/L := by
    apply (eq_div_iff (by exact_mod_cast hL.ne' : (L:ℂ) ≠ 0)).mpr
    rw [mul_assoc,hh,← mul_assoc,normw _ hj,one_mul]
  have hp (S : Finset (Fin L)) : pureDensity (tile u v S i) a b =
      pureDensity v a b + if i ∉ S then pureDensity u a b - pureDensity v a b else 0 := by
    by_cases e : i ∈ S <;> simp [tile,e]
  simp_rw [hp]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,ec,
    mul_add,← mul_assoc,normw _ hj,one_mul,← mul_assoc,hq]

lemma single {u v : Ket} (o : orth u v) (i : Fin L) (a b : Fin 2) {j : ℕ} (hj : j ≤ L) :
    siteReduction (pureDensity (braceKet L j u v)) i a b =
      pureDensity v a b + ((L:ℂ) - j) / L * (pureDensity u a b - pureDensity v a b) := by
  rw [← average u v i a b hj]
  let g := fun (T : Finset (Fin L)) (x : Qubits L) =>
    word u v T (Function.update x i (decide (b = 1)))
  let f := fun (S : Finset (Fin L)) (x : Qubits L) =>
    if bitIndex (x i) = a then word u v S x else 0
  have h := con (D L j) (D L j) (w L j) (w L j) f g
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro x _
    by_cases he : bitIndex (x i) = a <;> simp [f,g,pureDensity,expand,he]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [sum_eq_single_of_mem S hS]
  · simpa [f,g,ite_mul] using oneSite o S S rfl i a b
  · intro T hT hne
    have he : S.card = T.card := (mem_powersetCard.mp hS).2.trans (mem_powersetCard.mp hT).2.symm
    simpa [f,g,ite_mul,Ne.symm hne] using oneSite o S T he i a b

variable {N M : ℕ}
def d (N M : ℕ) : ℂ := ((N+M+1).choose M : ℂ)
def wt (N M : ℕ) (j : Fin (M+1)) : ℂ := ((N+M-j.val).choose N : ℂ) / d N M
lemma dpos (N M : ℕ) : d N M ≠ 0 := by
  unfold d
  exact_mod_cast (Nat.choose_pos (show M ≤ N+M+1 by omega)).ne'

lemma squares (N M : ℕ) (j : Fin (M+1)) :
    (notAmplitude N M j.val : ℂ) * conj (notAmplitude N M j.val : ℂ) = wt N M j := by
  rw [Complex.conj_ofReal,← sq,← Complex.ofReal_pow]
  unfold notAmplitude
  rw [mul_pow,mul_pow,← pow_mul,mul_comm j.val,pow_mul,neg_sq,one_pow,one_pow,
    one_mul,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp [wt,d,div_eq_mul_inv]

lemma traceOut (u : Ket) (hu : IsState u) (x y : Qubits M) :
    quantumComplements N M u x y =
    ∑ j : Fin (M+1), wt N M j * pureDensity (braceKet M j.val (theta u) u) x y := by
  let A := fun j : Fin (M+1) => braceKet (N+M) j.val u (theta u)
  let B := fun j : Fin (M+1) => braceKet M j.val (theta u) u
  let c := fun j : Fin (M+1) => (notAmplitude N M j.val : ℂ)
  have he (z : Qubits (N+M)) (r : Qubits M) :
      quantumOutput N M u (z,r) = ∑ j, c j * B j r * A j z := by
    simp [quantumOutput,c,B,A,tensorVec,mul_assoc,mul_comm]
  simp only [quantumComplements,traceLeft,pureDensity,Matrix.of_apply,he,map_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have step (k : Fin (M+1)) :
      (∑ z, c j * B j x * A j z * conj (c k * B k y * A k z)) =
      c j * conj (c k) * (B j x * conj (B k y)) * (if j = k then 1 else 0) := by
    simp only [← Fin.val_inj]
    rw [← braket (k := k.val) (basis u hu).1 (show j.val ≤ N+M by omega),Finset.mul_sum]
    exact sum_congr rfl fun z _ => by simp only [A,map_mul]; ring
  simp only [step, mul_ite,mul_one,mul_zero, sum_ite_eq,mem_univ,if_true,c,B,squares]

lemma hockey (N M k : ℕ) (hk : N ≤ k) :
    (∑ j : Fin (M+1), ((N+M-j.val).choose k : ℂ)) = ((N+M+1).choose (k+1) : ℂ) := by
  have h : (∑ j : Fin (M+1), (N+M-j.val).choose k) = (N+M+1).choose (k+1) := by
    rw [← Nat.sum_Icc_choose]
    trans ∑ i ∈ Icc N (N+M), i.choose k
    · apply sum_bij (fun j _ => N+M-j.val)
      · intro j _; rw [mem_Icc]; omega
      · intro j _ i _ he; apply Fin.ext; omega
      · intro i hi
        rw [mem_Icc] at hi
        exact ⟨⟨N+M-i, by omega⟩,mem_univ _,by simp; omega⟩
      · intros; rfl
    · symm
      apply sum_subset (Icc_subset_Icc hk le_rfl)
      intro i hi h
      simp only [mem_Icc] at *
      exact Nat.choose_eq_zero_of_lt (by omega)
  exact_mod_cast h

lemma mass (N M : ℕ) : (∑ j, wt N M j) = 1 := by
  unfold wt
  rw [← Finset.sum_div,hockey N M N le_rfl]
  have eq : (N+M+1).choose (N+1) = (N+M+1).choose M :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [eq]
  exact div_self (dpos N M)

lemma mean (N M : ℕ) (hM : 1 ≤ M) :
    (∑ j, wt N M j * (((M:ℂ) - j.val)/M)) = ((N:ℂ)+1)/(N+2) := by
  have step (j : Fin (M+1)) : wt N M j * (((M:ℂ) - j.val)/M) =
      ((N:ℂ)+1) * ((N+M-j.val).choose (N+1) : ℂ) / (d N M * M) := by
    unfold wt
    rw [div_mul_div_comm]
    congr 1
    rw [mul_comm ((N:ℂ)+1),← Nat.cast_sub (show j.val ≤ M by omega)]
    exact_mod_cast (show (N+M-j.val).choose N * (M-j.val) =
        (N+M-j.val).choose (N+1) * (N+1) by rw [Nat.choose_succ_right_eq]; congr 1; omega)
  simp_rw [step]
  rw [← sum_div,← Finset.mul_sum,hockey N M (N+1) (by omega)]
  have H : ((N+M+1).choose (N+1+1):ℂ) * ((N:ℂ)+2) = d N M * M := by
    unfold d
    exact_mod_cast (show (N+M+1).choose (N+1+1) * (N+2) = (N+M+1).choose M * M by
      rw [Nat.choose_succ_right_eq,show (N+M+1).choose (N+1) = (N+M+1).choose M from
        Nat.choose_symm_of_eq_add (by omega), show N+M+1-(N+1)=M by omega])
  apply (div_eq_div_iff (mul_ne_zero (dpos N M) (by exact_mod_cast (show 0 < M by omega).ne'))
    (by exact_mod_cast (show 0 < N+2 by omega).ne' : (N:ℂ)+2 ≠ 0)).mpr
  rw [mul_assoc,H]

lemma perp (u : Ket) (hu : IsState u) : pureDensity (theta u) = orthogonalDensity u := by
  have h := (basis u hu).1 false false
  simp [bitIndex] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pureDensity,theta,orthogonalDensity] <;>
    first | (ring; done) | linear_combination h

theorem output (N M : ℕ) (hM : 1 ≤ M) (u : Ket) (hu : IsState u) (i : Fin M) :
    siteReduction (quantumComplements N M u) i = complementOutput N u := by
  ext a b
  have ht : siteReduction (quantumComplements N M u) i a b =
      ∑ j : Fin (M+1), wt N M j *
        siteReduction (pureDensity (braceKet M j.val (theta u) u)) i a b := by
    unfold siteReduction
    simp only [traceOut u hu, Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin (M+1))))]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [ht]
  have he (j : Fin (M+1)) := single (basis u hu).2 i a b (show j.val ≤ M by omega)
  simp_rw [he,mul_add,← mul_assoc]
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,mass,mean N M hM,perp u hu]
  simp only [complementOutput,orthogonalDensity,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  have ne : (N:ℂ)+2 ≠ 0 := by exact_mod_cast (show 0 < N+2 by omega).ne'
  field_simp
  ring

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

theorem reduction (N M : ℕ) (hM : 1 ≤ M) (u : Ket) (hu : IsState u)
    (estimate : measurementNot N (pureDensity (symmetricQubitKet N u)) = complementOutput N u) :
    ∀ i : Fin M, siteReduction (quantumComplements N M u) i = complementOutput N u ∧
      siteReduction (quantumComplements N M u) i =
        measurementNot N (pureDensity (symmetricQubitKet N u)) ∧
      effectProb (orthogonalDensity u) (siteReduction (quantumComplements N M u) i) =
        ((N : ℝ) + 1) / (N + 2) := by
  intro i
  rw [output N M hM u hu i,estimate,score N u hu]
  exact ⟨rfl,rfl,rfl⟩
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

theorem solution (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : IsState psi) :
    ∀ i : Fin M,
      siteReduction (quantumComplements N M psi) i = complementOutput N psi ∧
      siteReduction (quantumComplements N M psi) i =
        measurementNot N (pureDensity (symmetricQubitKet N psi)) ∧
      effectProb (orthogonalDensity psi) (siteReduction (quantumComplements N M psi) i) =
        ((N : ℝ) + 1) / (N + 2) := by
  exact Anti.reduction N M hM psi hpsi (Moment.result N hN psi hpsi)

end
