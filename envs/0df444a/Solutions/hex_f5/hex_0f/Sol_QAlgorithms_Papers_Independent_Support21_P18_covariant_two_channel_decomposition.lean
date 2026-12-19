-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.covariant_two_channel_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:34:45.424979+00:00
-- url     : https://prove2.me/submissions/3916ef5d-d657-4516-8c03-ea6c43fb8c1c

import Theorems.hex_d6.hex_2a.Thm_QAlgorithms_Papers_Independent_Support21_P18_optimal_universal_not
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

end Anti
namespace Gate
open Anti Finset
variable {N M L : ℕ}
abbrev V (I : Type) := EuclideanSpace ℂ I
def s (L j : ℕ) : ℂ := (Real.sqrt (L.choose j:ℝ) : ℂ)
lemma sn {j : ℕ} (hj : j ≤ L) : s L j ≠ 0 := by
  have h : 0 < (L.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  unfold s
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

lemma splitWord (S : Finset (Fin L)) (f g : Fin L → ℂ) :
    (∏ i, if i ∈ S then f i else g i) = (∏ i ∈ S, f i) * ∏ i ∈ univ \ S, g i := by
  rw [prod_ite]
  simp [Finset.sdiff_eq_filter]

lemma inn {I : Type} [Fintype I] (u v : V I) :
    inner ℂ u v = ∑ x, v x * conj (u x) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]

open Polynomial
lemma extract (L : ℕ) (f : Fin (L+1) → ℂ) (p : Polynomial ℂ)
    (h : ∀ z : ℂ, (∑ j, f j * z ^ j.val) = p.eval z) (j : Fin (L+1)) :
    f j = p.coeff j.val := by
  have hh : ∑ j, C (f j) * X ^ j.val = p := by
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_finsetSum] using h z
  rw [← hh,finsetSum_coeff]
  simp [Fin.val_inj]

lemma unique (L : ℕ) (f g : Fin (L+1) → ℂ)
    (h : ∀ z : ℂ, (∑ j, f j * z ^ j.val) = ∑ j, g j * z ^ j.val) (j : Fin (L+1)) :
    f j = g j := by
  refine (extract L f (∑ i, C (g i) * X ^ i.val) ?_ j).trans ?_
  · intro z
    simp [Polynomial.eval_finsetSum,h z]
  · rw [finsetSum_coeff]
    simp [Fin.val_inj]

end Gate
namespace Tomography
open Polynomial Finset
variable {N : ℕ}
abbrev B := SymmetricBasis

lemma realTest (p : Polynomial ℂ) (h : ∀ r : ℝ, p.eval (r:ℂ) = 0) (z : ℂ) : p.eval z = 0 := by
  have e : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨r,rfl⟩
    simp [h]
  rw [e,eval_zero]

def form (c : Matrix (B N) (B N) ℂ) (z w : ℂ) :=
  ∑ i, ∑ j, c i j * z ^ i.val * w ^ j.val

lemma extend (c : Matrix (B N) (B N) ℂ) (h : ∀ z, form c z (conj z) = 0)
    (z w : ℂ) : form c z w = 0 := by
  have aux (a : ℝ) (b : ℂ) : form c (a + Complex.I*b) (a - Complex.I*b) = 0 := by
    let p : Polynomial ℂ := ∑ i, ∑ j, C (c i j) * (C (a:ℂ) + C Complex.I * X) ^ i.val *
        (C (a:ℂ) - C Complex.I * X) ^ j.val
    have hp (t : ℂ) : p.eval t = form c (a + Complex.I*t) (a - Complex.I*t) := by
      simp [p,form,Polynomial.eval_finsetSum]
    rw [← hp]
    apply realTest
    intro r
    rw [hp]
    simpa [sub_eq_add_neg] using h ((a:ℂ) + Complex.I*(r:ℂ))
  have full (a b : ℂ) : form c (a + Complex.I*b) (a - Complex.I*b) = 0 := by
    let p : Polynomial ℂ := ∑ i, ∑ j, C (c i j) * (X + C (Complex.I*b)) ^ i.val *
        (X - C (Complex.I*b)) ^ j.val
    have hp (t : ℂ) : p.eval t = form c (t + Complex.I*b) (t - Complex.I*b) := by
      simp [p,form,Polynomial.eval_finsetSum]
    rw [← hp]
    exact realTest p (fun r => (hp r).trans (aux r b)) a
  have e := full ((z+w)/2) ((z-w)/2 / Complex.I)
  rwa [mul_div_cancel₀ _ Complex.I_ne_zero,show (z+w)/2+(z-w)/2=z by ring,
    show (z+w)/2-(z-w)/2=w by ring] at e

lemma recover (c : Matrix (B N) (B N) ℂ) (h : ∀ z, form c z (conj z) = 0) :
    c = 0 := by
  have a (w : ℂ) (i : B N) : (∑ j, c i j * w ^ j.val) = 0 := by
    apply Gate.unique N (fun k => ∑ j, c k j * w ^ j.val) (fun _ => 0) _ i
    intro z
    simpa [form,Finset.sum_mul,mul_right_comm] using extend c h z w
  ext i j
  apply Gate.unique N (fun k => c i k) (fun _ => 0) _ j
  intro w
  simpa using a w i

lemma coherent_test (c : Matrix (B N) (B N) ℂ)
    (h : ∀ u : Anti.Ket, IsState u → (∑ i, ∑ j, c i j *
      pureDensity (symmetricQubitKet N u) i j) = 0) : c = 0 := by
  let d : Matrix (B N) (B N) ℂ := Matrix.of fun i j => c i j * Gate.s N i.val * Gate.s N j.val
  have e : d = 0 := by
    apply recover
    intro z
    let u : Anti.Ket := WithLp.toLp 2 ![1,z]
    have hu : u ≠ 0 := by
      intro h0
      have hh := congrArg (fun x : Anti.Ket => x 0) h0
      simp [u] at hh
    let r := (‖u‖:ℂ)⁻¹
    have hr : r ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hu)
    have hn : IsState (r • u) := by
      simp [IsState,r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N hr) (pow_ne_zero N (show conj r ≠ 0 by simpa using hr)))
    rw [mul_zero,← h (r • u) hn]
    unfold form
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ N := Nat.le_of_lt_succ j.isLt
    simp [d,Gate.s,pureDensity,symmetricQubitKet,u,mul_pow]
    rw [show r^N=r^(N-i.val)*r^i.val by rw [← pow_add,Nat.sub_add_cancel hi],
      show conj r^N=conj r^(N-j.val)*conj r^j.val by rw [← pow_add,Nat.sub_add_cancel hj]]
    ring
  ext i j
  have he := congrArg (fun X : Matrix (B N) (B N) ℂ => X i j) e
  change c i j * Gate.s N i.val * Gate.s N j.val = 0 at he
  have hi := Gate.sn (L := N) (j := i.val) (by omega)
  have hj := Gate.sn (L := N) (j := j.val) (by omega)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hj)).resolve_right hi

abbrev In (N : ℕ) := Matrix (B N) (B N) ℂ
lemma functional (F : In N →ₗ[ℂ] ℂ)
    (h : ∀ u : Anti.Ket, IsState u → F (pureDensity (symmetricQubitKet N u)) = 0) :
    ∀ X, F X = 0 := by
  let c : In N := Matrix.of fun i j => F (Matrix.single i j 1)
  have e (X : In N) : (∑ i, ∑ j, c i j * X i j) = F X := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change F (Matrix.single i j 1) * _ = _
    rw [mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  have hc := coherent_test c (fun u hu => (e _).trans (h u hu))
  intro X
  rw [← e,hc]
  simp
end Tomography
namespace Rot
open Matrix Finset
abbrev V (I : Type) := EuclideanSpace ℂ I
abbrev Ket := V (Fin 2)
abbrev B := SymmetricBasis
abbrev Sq (I : Type) := Matrix I I ℂ
abbrev G := Matrix.unitaryGroup (Fin 2) ℂ
variable {N : ℕ}
def bits (N : ℕ) : Finset (Fin N) ≃ Qubits N where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i
  left_inv S := by ext; simp
  right_inv x := by funext i; simp

lemma count (S : Finset (Fin N)) : hammingWeight (bits N S) = S.card := by
  simp [hammingWeight,bits]

lemma hw (x : Qubits N) : hammingWeight x ≤ N := by
  unfold hammingWeight
  simpa using card_le_univ (univ.filter fun i => x i)

lemma mon (u : Ket) (x : Qubits N) :
    physicalPower N u x = u 0 ^ (N-hammingWeight x) * u 1 ^ hammingWeight x := by
  let S := univ.filter fun i => x i = true
  have e (i : Fin N) : u (bitIndex (x i)) = if i ∈ S then u 1 else u 0 := by
    cases h : x i <;> simp [S,h,bitIndex]
  simp only [physicalPower,e]
  rw [Gate.splitWord,prod_const,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,mul_comm]
  rfl

lemma toPhys (N : ℕ) (u : Ket) :
    (occupationEmbedding N) *ᵥ (symmetricQubitKet N u).ofLp = (physicalPower N u).ofLp := by
  ext x
  change _ = physicalPower N u x
  let i : B N := ⟨hammingWeight x, Nat.lt_succ_of_le (hw x)⟩
  rw [mon]
  change (∑ j : B N, occupationEmbedding N x j * symmetricQubitKet N u j) = _
  rw [sum_eq_single i]
  · change (if hammingWeight x = i.val then (Gate.s N i.val)⁻¹ else 0) *
      (Gate.s N i.val * u 0^(N-i.val) * u 1^i.val) = _
    rw [if_pos rfl,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (Gate.sn (hw x)),one_mul]
  · intro j _ hj
    simp [occupationEmbedding,show hammingWeight x ≠ j.val from fun h => hj (Fin.ext h.symm)]
  · simp

lemma emb (N : ℕ) : (occupationEmbedding N)ᴴ * occupationEmbedding N = 1 := by
  ext i j
  rw [Matrix.mul_apply,← (bits N).sum_comp,Matrix.one_apply]
  have e : (∑ S : Finset (Fin N), if S.card = i.val then (1:ℂ) else 0) = (N.choose i.val:ℂ) := by
    rw [← sum_filter]
    have h : univ.filter (fun S : Finset (Fin N) => S.card = i.val) = powersetCard i.val univ := by ext; simp
    simp [h]
  by_cases h : i = j
  · subst j
    have ne := Gate.sn (L := N) (j := i.val) (by omega)
    have z : Gate.s N i.val * Gate.s N i.val = (N.choose i.val:ℂ) := by
      simp [Gate.s,← Complex.ofReal_mul,Real.mul_self_sqrt]
    rw [if_pos rfl]
    calc
      _ = (Gate.s N i.val * Gate.s N i.val)⁻¹ *
          ∑ S : Finset (Fin N), if S.card = i.val then (1:ℂ) else 0 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun S _ => ?_
        by_cases hh : S.card = i.val <;> simp [occupationEmbedding,count,hh,Gate.s,mul_comm]
      _ = 1 := by rw [e,← z,inv_mul_cancel₀ (mul_ne_zero ne ne)]
  · rw [if_neg h]
    apply sum_eq_zero
    intro S _
    by_cases hh : S.card = i.val
    · simp [occupationEmbedding,count,hh,show i.val ≠ j.val from fun e => h (Fin.ext e)]
    · simp [occupationEmbedding,count,hh]

lemma phys (N : ℕ) (U : Sq (Fin 2)) (u : Ket) :
    tensorRotation N U *ᵥ (physicalPower N u).ofLp = (physicalPower N (act U u)).ofLp := by
  ext x
  change (∑ y : Qubits N, (∏ i, U (bitIndex (x i)) (bitIndex (y i))) * ∏ i, u (bitIndex (y i))) =
    ∏ i, ∑ b, U (bitIndex (x i)) b * u b
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N => Bool)
    (fun i b => U (bitIndex (x i)) (bitIndex b) * u (bitIndex b))]
  simp [bitIndex,Fin.sum_univ_two,add_comm]

lemma coherent (N : ℕ) (U : Sq (Fin 2)) (u : Ket) :
    act (symmetricAction N U) (symmetricQubitKet N u) = symmetricQubitKet N (act U u) := by
  apply WithLp.ofLp_injective
  change ((occupationEmbedding N)ᴴ * tensorRotation N U * occupationEmbedding N) *ᵥ
    (symmetricQubitKet N u).ofLp = _
  rw [← Matrix.mulVec_mulVec,toPhys,← Matrix.mulVec_mulVec,phys,← toPhys,Matrix.mulVec_mulVec,emb,one_mulVec]

lemma extQ (X Y : Sq (B N)) (he : ∀ u : Ket, act X (symmetricQubitKet N u) =
    act Y (symmetricQubitKet N u)) : X = Y := by
  ext i j
  apply mul_right_cancel₀ (Gate.sn (L:=N) (j:=j.val) (by omega))
  refine Gate.unique N (fun k => X i k * Gate.s N k.val) (fun k => Y i k * Gate.s N k.val) ?_ j
  intro z
  have h := congrArg (fun t => t.ofLp i) (he (WithLp.toLp 2 ![1,z]))
  simpa [act,symmetricQubitKet,mulVec,dotProduct,Gate.s,mul_assoc] using h

lemma mult (N : ℕ) (U V : Sq (Fin 2)) :
    symmetricAction N (U*V) = symmetricAction N U * symmetricAction N V := by
  have ma {I : Type} [Fintype I] (X Y : Sq I) (u : EuclideanSpace ℂ I) :
      act (X * Y) u = act X (act Y u) := by simp [act,Matrix.mulVec_mulVec]
  apply extQ
  intro u
  rw [ma,coherent,coherent,coherent,ma]

lemma id (N : ℕ) : symmetricAction N 1 = 1 := by
  apply extQ
  intro u
  rw [coherent]
  simp [act]

lemma adj (N : ℕ) (U : Sq (Fin 2)) :
    symmetricAction N Uᴴ = (symmetricAction N U)ᴴ := by
  have e : tensorRotation N Uᴴ = (tensorRotation N U)ᴴ := by
    ext x y
    simp [tensorRotation,qubitOperatorPower,QAlgorithms.Papers.Independent.Information100.P63.tensorPower]
  rw [symmetricAction,symmetricAction,e,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma unit (N : ℕ) (U : G) : (symmetricAction N U.val)ᴴ * symmetricAction N U.val = 1 := by
  rw [← adj,← mult,show U.valᴴ * U.val = 1 from U.property.1,id]
lemma pure {I : Type} [Fintype I] (U : Sq I) (v : V I) :
    pureDensity (act U v) = U * pureDensity v * Uᴴ := by
  change _ = U * vecMulVec v.ofLp (star v.ofLp) * Uᴴ
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_conjTranspose,star_star]; rfl

lemma actState (U : G) (u : Ket) (hu : IsState u) : IsState (act U.val u) := by
  have e (v : Ket) : (pureDensity v).trace = inner ℂ v v := (Gate.inn v v).symm
  have h : inner ℂ (act U.val u) (act U.val u) = inner ℂ u u := by
    rw [← e,← e,pure,trace_mul_cycle,show U.valᴴ * U.val = 1 from U.property.1,one_mul]
  unfold IsState
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,show ‖u‖ = 1 from hu] at h
  have hh := congrArg Complex.re h
  simp [sq, Complex.mul_re] at hh
  nlinarith [norm_nonneg (act U.val u)]

abbrev T (N : ℕ) := Superop (B N) (Fin 2)
def err (F : T N) (u : Ket) : ℝ := effectProb (pureDensity u) (F (pureDensity (symmetricQubitKet N u)))
lemma rotErr (U : G) (F : T N) (u : Ket) :
    err (rotateGate N U F) u = err F (act U.val u) := by
  unfold err effectProb
  rw [← coherent,pure,pure,rotateGate,conjSuperop,conjSuperop,conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc]

lemma column (v : Ket) (hv : IsState v) : ∃ U : G, act U.val (ket 0) = v := by
  let A : Sq (Fin 2) := Matrix.of fun i j => if j = 0 then v i else theta v i
  have h : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
    ext i j
    have e := (Anti.basis v hv).1 (decide (j ≠ 0)) (decide (i ≠ 0))
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,A,bitIndex,mul_comm,add_comm] using e
  refine ⟨⟨A,h⟩,?_⟩
  change act A _ = _
  ext i
  simp [act,A,ket]

lemma flat (F : T N) (hc : IsUniversallyCovariant N F) (u : Ket) (hu : IsState u) :
    err F u = err F (ket 0) := by
  obtain ⟨U,hU⟩ := column u hu
  rw [← hU,← rotErr,hc U]
end Rot
namespace Spin
open Rot Matrix Finset
variable {N : ℕ}
def ix (x : Fin 2) (i : B N) : B (N+1) := ⟨i.val+x.val,by unfold B SymmetricBasis at *; omega⟩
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

lemma rt_ne {n : ℕ} (hn : 0 < n) : rt n ≠ 0 := by
  simp [rt,hn.ne']

lemma factors (x : Fin 2) (i : B N) :
    (Real.sqrt (((w x i + 1 : ℕ) : ℝ) / (N+1:ℝ)) : ℂ) =
    rt (w x i+1) / rt (N+1) := by
  simp [rt]
  rw [Real.sqrt_div (by positivity),Complex.ofReal_div]

lemma lowEntry (x : Fin 2) (i : B N) (k : B (N+1)) :
    lowerIsometry (N+1) (x,i) k =
      if k = ix x i then rt (w x i + 1) / rt (N+1) else 0 := by
  rw [← factors]
  by_cases e : k = ix x i
  · subst k
    fin_cases x <;> simp [lowerIsometry,ix,w,show N+1-i.val = N-i.val+1 by omega]
  · rw [if_neg e]
    fin_cases x
    · simp [lowerIsometry,show i.val ≠ k.val from by intro h; apply e; exact Fin.ext h.symm]
    · simp [lowerIsometry,show i.val+1 ≠ k.val from by intro h; apply e; exact Fin.ext h.symm]

lemma lowVec (N : ℕ) (u : Ket) :
    lowerIsometry (N+1) *ᵥ (symmetricQubitKet (N+1) u).ofLp =
    (tensorVec u (symmetricQubitKet N u)).ofLp := by
  ext ⟨x,i⟩
  change (∑ j, lowerIsometry (N+1) (x,i) j * symmetricQubitKet (N+1) u j) =
    u x * symmetricQubitKet N u i
  simp only [lowEntry,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [div_mul_eq_mul_div,← raiseKet,mul_div_cancel_left₀ _ (rt_ne (by omega))]

lemma upperEntry (i : B N) (j : B (N+1)) :
    upperIsometry N (0,j) i = (if j = ix 1 i then rt (w 1 i+1) / rt (N+2) else 0) ∧
    upperIsometry N (1,j) i = (if j = ix 0 i then -(rt (w 0 i+1) / rt (N+2)) else 0) := by
  simp [upperIsometry,w,ix,Fin.ext_iff,rt]
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Complex.ofReal_div,Complex.ofReal_div]
  exact ⟨rfl,rfl⟩

def delta (a b : Ket) := a 0 * b 1 - a 1 * b 0
lemma highVec (N : ℕ) (a b : Ket) :
    (upperIsometry N)ᴴ *ᵥ (tensorVec a (symmetricQubitKet (N+1) b)).ofLp =
    (rt (N+1) / rt (N+2) * delta a b) • (symmetricQubitKet N b).ofLp := by
  ext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    Matrix.conjTranspose_apply,(upperEntry i _).1,(upperEntry i _).2,tensorVec,
    apply_ite star,star_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,Pi.smul_apply,smul_eq_mul]
  have ha (n : ℕ) : star (rt n) = rt n := by simp [rt,← starRingEnd_apply]
  simp only [star_div₀,star_neg,ha,delta]
  linear_combination a 1 / rt (N+2) * raiseKet 0 i b - a 0 / rt (N+2) * raiseKet 1 i b

abbrev q := symmetricQubitKet
abbrev S := symmetricAction

lemma columns {I : Type} (X Y : Matrix I (B N) ℂ)
    (h : ∀ u : Ket, X *ᵥ (q N u).ofLp = Y *ᵥ (q N u).ofLp) : X = Y := by
  ext i j
  apply mul_right_cancel₀ (Gate.sn (L:=N) (j:=j.val) (by omega))
  refine Gate.unique N (fun k => X i k * Gate.s N k.val) (fun k => Y i k * Gate.s N k.val) ?_ j
  intro z
  have e := congrFun (h (WithLp.toLp 2 ![1,z])) i
  simpa [q,symmetricQubitKet,mulVec,dotProduct,Gate.s,mul_assoc] using e

lemma probeExt {I : Type} (X Y : Matrix I (Fin 2 × B N) ℂ)
    (h : ∀ a b : Ket, X *ᵥ (tensorVec a (q N b)).ofLp = Y *ᵥ (tensorVec a (q N b)).ofLp) :
    X = Y := by
  ext i ⟨x,j⟩
  suffices e : X.submatrix (fun i => i) (fun k => (x,k)) =
      Y.submatrix (fun i => i) (fun k => (x,k)) from congrFun (congrFun e i) j
  apply columns
  intro u
  ext r
  have e := congrFun (h (ket x) u) r
  simpa [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,tensorVec,ket,Pi.single_apply,
    mul_ite,ite_mul] using e

lemma tens (N : ℕ) (U : Sq (Fin 2)) (u v : Ket) :
    Matrix.kronecker U (S N U) *ᵥ (tensorVec u (q N v)).ofLp =
    (tensorVec (act U u) (q N (act U v))).ofLp := by
  unfold q
  rw [← coherent]
  ext ⟨i,j⟩
  change (∑ p : Fin 2 × B N, U i p.1 * S N U j p.2 * (u p.1 * q N v p.2)) =
    (∑ x, U i x * u x) * ∑ k, S N U j k * q N v k
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma spinVec (N : ℕ) (U : Sq (Fin 2)) (u : Ket) :
    S N U *ᵥ (q N u).ofLp = (q N (act U u)).ofLp :=
  congrArg (fun t => t.ofLp) (coherent N U u)

lemma lowInt (N : ℕ) (hn : 1 ≤ N) (U : Sq (Fin 2)) :
    Matrix.kronecker U (S (N-1) U) * lowerIsometry N = lowerIsometry N * S N U := by
  cases N with
  | zero => omega
  | succ n =>
    apply columns
    intro u
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,spinVec,lowVec,lowVec]
    exact tens n U u u

lemma deltaRot (U : Sq (Fin 2)) (a b : Ket) :
    delta (act U a) (act U b) = U.det * delta a b := by
  simp [delta,act,Matrix.det_fin_two]
  ring

lemma highAdj (N : ℕ) (U : Sq (Fin 2)) :
    (upperIsometry N)ᴴ * Matrix.kronecker U (S (N+1) U) =
    U.det • (S N U * (upperIsometry N)ᴴ) := by
  apply probeExt
  intro a b
  rw [← Matrix.mulVec_mulVec,tens,highVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,highVec,
    Matrix.mulVec_smul,spinVec,deltaRot,smul_smul]
  congr 1
  ring

lemma highInt (N : ℕ) (U : Sq (Fin 2)) :
    Matrix.kronecker U (S (N+1) U) * upperIsometry N =
    U.det • (upperIsometry N * S N U) := by
  have h := congrArg Matrix.conjTranspose (highAdj N Uᴴ)
  simpa only [S,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.det_conjTranspose,
    star_star,Matrix.kronecker,Matrix.conjTranspose_kronecker,Rot.adj,Matrix.conjTranspose_conjTranspose] using h

lemma rootSq (a b : ℕ) :
    star (rt a / rt b) * (rt a / rt b) = (a:ℂ) / b := by
  have ha (n : ℕ) : star (rt n) = rt n := by simp [rt,← starRingEnd_apply]
  rw [star_div₀,ha,ha,div_mul_div_comm,rt_sq,rt_sq]

lemma highIso (N : ℕ) : (upperIsometry N)ᴴ * upperIsometry N = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.conjTranspose_apply,
    (upperEntry i _).1,(upperEntry i _).2,(upperEntry j _).1,(upperEntry j _).2,apply_ite star,
    star_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,Matrix.one_apply]
  have e (x : Fin 2) : ix x i = ix x j ↔ i=j := by simp [ix,Fin.ext_iff]
  by_cases h : i=j
  · subst j
    simp only [if_true,star_neg,neg_mul_neg,rootSq]
    have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    rw [← add_div]
    simp only [w,one_ne_zero,if_false,if_true,Nat.cast_add,Nat.cast_sub hi,Nat.cast_one]
    rw [show (i.val:ℂ)+1+((N:ℂ)-i.val+1) = (N:ℂ)+↑(2:ℕ) by push_cast;ring]
    exact div_self (by exact_mod_cast (show N+2 ≠ 0 by omega))
  · simp [e,h]

lemma lowCross {n : ℕ} (i j : B (n+1)) (h : i ≠ j) :
    ((lowerIsometry (n+1))ᴴ * lowerIsometry (n+1)) i j = 0 := by
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  rintro ⟨x,k⟩ _
  rw [Matrix.conjTranspose_apply,lowEntry,lowEntry]
  split_ifs <;> simp_all

lemma lowPart {n : ℕ} (i : B (n+1)) (x : Fin 2) :
    (∑ k : B n, star (lowerIsometry (n+1) (x,k) i) * lowerIsometry (n+1) (x,k) i) =
    (w x i : ℂ) / ↑(n+1:ℕ) := by
  have one (k : B n) : star (lowerIsometry (n+1) (x,k) i) * lowerIsometry (n+1) (x,k) i =
      if i = ix x k then (w x i : ℂ) / ↑(n+1:ℕ) else 0 := by
    rw [lowEntry]
    split_ifs with he
    · subst i
      rw [rootSq]
      have e : w x (ix x k) = w x k + 1 := by
        fin_cases x <;> simp [w,ix] <;> omega
      rw [e]
    · simp
  simp_rw [one]
  by_cases hz : w x i = 0
  · simp [hz]
  have hex : ∃ k : B n, i = ix x k := by
    have hi : i.val < n+1+1 := i.isLt
    fin_cases x
    · simp [w] at hz
      exact ⟨⟨i.val,by omega⟩,Fin.ext rfl⟩
    · simp [w] at hz
      have hi0 : i.val ≠ 0 := fun e => hz (Fin.ext e)
      exact ⟨⟨i.val-1,by omega⟩,Fin.ext (by simp [ix]; omega)⟩
  obtain ⟨k,rfl⟩ := hex
  have h (l : B n) : ix x k = ix x l ↔ k=l := by simp [ix,Fin.ext_iff]
  simp [h]

lemma lowIso (N : ℕ) (hn : 1 ≤ N) : (lowerIsometry N)ᴴ * lowerIsometry N = 1 := by
  cases N with
  | zero => omega
  | succ n =>
    ext i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst j
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
      refine (congrArg₂ (· + ·) (lowPart i 0) (lowPart i 1)).trans ?_
      rw [← add_div,← Nat.cast_add,show w 0 i+w 1 i=n+1 by simp [w]; omega]
      exact div_self (by exact_mod_cast (show n+1 ≠ 0 by omega))
    · exact lowCross i j h

variable {M : ℕ}
abbrev Iso (N M : ℕ) := Matrix (Fin 2 × B M) (B N) ℂ
def discard (L : Iso N M) : T N := fun X => traceRight (L * X * Lᴴ)
def K (L : Iso N M) (j : B M) : Matrix (Fin 2) (B N) ℂ := Matrix.of fun x i => L (x,j) i

lemma valid (L : Iso N M) (h : Lᴴ * L = 1) : IsChannel (discard L) := by
  refine ⟨M+1,K L,?_,?_⟩
  · unfold IsKrausFamily
    rw [← h]
    ext i j
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,K,Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  · intro X
    ext x y
    simp only [discard,krausApply,traceRight,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,K]

lemma traceDiscard (L : Iso N M) (X : Sq (B N)) (A : Sq (Fin 2)) :
    (discard L X * A).trace =
    (X * Lᴴ * Matrix.kronecker A (1 : Sq (B M)) * L).trace := by
  rw [Matrix.trace_mul_comm (_ * _ * _) L]
  simp only [← Matrix.mul_assoc]
  let Y := L * X * Lᴴ
  change (traceRight Y * A).trace = (Y * Matrix.kronecker A (1 : Sq (B M))).trace
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,traceRight,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Finset.sum_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

lemma traceExt {I : Type} [Fintype I] [DecidableEq I] {X Y : Sq I}
    (h : ∀ A, (X*A).trace = (Y*A).trace) : X = Y := by
  ext i j
  have e := h (Matrix.single j i 1)
  simpa [Matrix.trace_mul_single] using e

lemma cancelKron (U : G) (M : ℕ) (A : Sq (Fin 2)) :
    (Matrix.kronecker U.val (S M U.val))ᴴ *
      Matrix.kronecker (U.val * A * U.valᴴ) (1 : Sq (B M)) *
      Matrix.kronecker U.val (S M U.val) = Matrix.kronecker A (1 : Sq (B M)) := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  unfold Matrix.kronecker
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Rot.unit,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
    Matrix.mul_assoc,hu,Matrix.mul_one]

lemma equivariant (L : Iso N M) (h : ∀ U : G, ∃ c : ℂ, star c * c = 1 ∧
    Matrix.kronecker U.val (S M U.val) * L = c • (L * S N U.val)) :
    IsUniversallyCovariant N (discard L) := by
  intro U
  funext X
  apply traceExt
  intro A
  obtain ⟨c,hc,he⟩ := h U
  let D := Matrix.kronecker (U.val*A*U.valᴴ) (1 : Sq (B M))
  let R := S N U.val
  let W := Matrix.kronecker U.val (S M U.val)
  have eq : Rᴴ * Lᴴ * D * L * R = Lᴴ * Matrix.kronecker A (1 : Sq (B M)) * L := by
    have hh : (W*L)ᴴ * D * (W*L) = Lᴴ * Matrix.kronecker A (1 : Sq (B M)) * L := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc D,← Matrix.mul_assoc,
        Matrix.mul_assoc Lᴴ,← Matrix.mul_assoc Wᴴ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc (Wᴴ * D),show Wᴴ * D * W = Matrix.kronecker A (1 : Sq (B M)) from cancelKron U M A]
    rw [he,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hc,one_smul,Matrix.conjTranspose_mul] at hh
    simpa only [Matrix.mul_assoc] using hh
  change (U.valᴴ * discard L (R * X * Rᴴ) * U.valᴴᴴ * A).trace = _
  rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc _ U.val A,
    Matrix.trace_mul_comm (U.valᴴ * _) _,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    traceDiscard,traceDiscard]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R,← Matrix.mul_assoc U.val A]
  simp only [D,Matrix.mul_assoc] at eq ⊢
  rw [eq]

lemma lowCov (N : ℕ) : 1 ≤ N → IsUniversallyCovariant N (lowerChannel N) := by
  intro hn
  apply equivariant (lowerIsometry N)
  intro U
  exact ⟨1,by simp,by rw [one_smul]; exact lowInt N hn U.val⟩

lemma highCov (N : ℕ) : IsUniversallyCovariant N (upperChannel N) := by
  apply equivariant (upperIsometry N)
  intro U
  refine ⟨U.val.det,?_,highInt N U.val⟩
  rw [← Matrix.det_conjTranspose,← Matrix.det_mul,show U.valᴴ * U.val = 1 from U.property.1,
    Matrix.det_one]

def ref (N : ℕ) := pureDensity (q N (ket 0))
lemma refVec (N : ℕ) : q N (ket 0) = ket (0 : B N) := by
  ext i
  by_cases h : i=0
  · subst i
    simp [q,symmetricQubitKet,ket]
  · have he : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [q,symmetricQubitKet,ket,h,zero_pow he]

lemma refZero (N : ℕ) : ref N = Matrix.single 0 0 1 := by
  rw [ref,refVec]
  ext i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [pureDensity,ket,Matrix.single,hi,hj] <;> grind

lemma valErr (F : T N) (h : IsUniversallyCovariant N F) :
    notError N F = (F (ref N) 0 0).re := by
  have e : errorValues N F = {Rot.err F (ket 0)} := by
    ext r
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Rot.flat F h u hu
    · rintro (rfl : _ = _)
      exact ⟨ket 0,by simp [IsState,ket],rfl⟩
  rw [notError,e,csSup_singleton]
  change (pureDensity (ket 0) * F (ref N)).trace.re = _
  simp [Matrix.trace,Matrix.mul_apply,pureDensity,ket]

lemma endpoint (L : Iso N M) :
    discard L (ref N) 0 0 = ∑ j, L (0,j) 0 * star (L (0,j) 0) := by
  rw [refZero]
  simp [discard,traceRight,Matrix.mul_apply,Matrix.single,ite_and,mul_ite,ite_mul]

lemma lowVal (N : ℕ) (hn : 1 ≤ N) : notError N (lowerChannel N) = 1 := by
  rw [valErr _ (lowCov N hn)]
  change (discard (lowerIsometry N) (ref N) 0 0).re = 1
  rw [endpoint]
  have e (j : B (N-1)) : lowerIsometry N (0,j) 0 = if j = 0 then 1 else 0 := by
    have h : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [lowerIsometry,div_self h]
  simp [e,apply_ite star]

lemma highVal (N : ℕ) : notError N (upperChannel N) = 1 / ((N:ℝ)+2) := by
  rw [valErr _ (highCov N)]
  change (discard (upperIsometry N) (ref N) 0 0).re = _
  rw [endpoint]
  simp only [fun j => (upperEntry (0:B N) j).1,apply_ite star,star_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]
  rw [mul_comm,rootSq]
  simp [w,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,← Complex.ofReal_add,
    ← Complex.ofReal_one,← Complex.ofReal_div]

lemma applyCov (F : T N) (hc : IsUniversallyCovariant N F) (U : G) :
    F (pureDensity (q N (act U.val (ket 0)))) = U.val * F (ref N) * U.valᴴ := by
  have e := congrFun (hc U) (ref N)
  have h : U.val * U.valᴴ = 1 := U.property.2
  simp only [rotateGate,conjSuperop,conjTranspose_conjTranspose] at e
  unfold q
  rw [← Rot.coherent,Rot.pure,← e]
  unfold ref q
  simp only [← Matrix.mul_assoc]
  rw [h,Matrix.one_mul,Matrix.mul_assoc _ U.val U.valᴴ,h,Matrix.mul_one]

def sign : G := by
  refine ⟨!![1,0;0,-1],?_⟩
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma off (F : T N) (hc : IsUniversallyCovariant N F) :
    F (ref N) 0 1 = 0 ∧ F (ref N) 1 0 = 0 := by
  have e := applyCov F hc sign
  rw [show act sign.val (ket 0) = ket 0 by ext i; fin_cases i <;> simp [act,sign,ket]] at e
  change F (ref N) = _ at e
  have a := congrArg (fun Y => Y 0 1) e
  have b := congrArg (fun Y => Y 1 0) e
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] at a b
  simp [sign] at a b
  constructor
  · linear_combination a / 2
  · linear_combination b / 2

lemma diagInfo (F : T N) (ht : IsChannel F) :
    F (ref N) 0 0 + F (ref N) 1 1 = 1 ∧ ∀ i, 0 ≤ F (ref N) i i := by
  obtain ⟨m,E,he,h⟩ := ht
  rw [h]
  constructor
  · rw [← show (krausApply E (ref N)).trace = krausApply E (ref N) 0 0 + krausApply E (ref N) 1 1 by simp [Matrix.trace,Fin.sum_univ_two]]
    unfold IsKrausFamily at he
    rw [krausApply,Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (E _) (ref N)]
    rw [← Matrix.trace_sum,← Finset.sum_mul,he,Matrix.one_mul,refZero]
    simp
  · intro i
    rw [krausApply,Matrix.sum_apply,refZero]
    apply Finset.sum_nonneg
    intro j _
    simpa [Matrix.mul_apply,Matrix.single,ite_and,mul_ite,ite_mul] using
      (mul_star_self_nonneg (E j i 0))

lemma formRef (F : T N) (ht : IsChannel F) (hc : IsUniversallyCovariant N F) :
    F (ref N) = !![(notError N F:ℂ),0;0,1-(notError N F:ℂ)] ∧ notError N F ≤ 1 := by
  obtain ⟨tr,hp⟩ := diagInfo F ht
  have a := (Complex.nonneg_iff.mp (hp 0)).2
  have b := (Complex.nonneg_iff.mp (hp 1)).1
  have x : (notError N F:ℂ) = F (ref N) 0 0 := by
    rw [valErr F hc]
    exact Complex.ext rfl a
  constructor
  · rw [x]
    obtain ⟨h01,h10⟩ := off F hc
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01,h10]
    linear_combination tr
  · rw [valErr F hc]
    have e := congrArg Complex.re tr
    simp only [Complex.add_re,Complex.one_re] at e
    linarith

def entry (F : T N) (ht : IsChannel F) (i j : Fin 2) : Tomography.In N →ₗ[ℂ] ℂ where
  toFun X := F X i j
  map_add' X Y := by
    obtain ⟨m,E,_,he⟩ := ht
    simp only [he,krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib,Matrix.add_apply]
  map_smul' a X := by
    obtain ⟨m,E,_,he⟩ := ht
    simp [he,krausApply,← Finset.smul_sum]

lemma mixture (F L H : T N) (f : IsChannel F) (l : IsChannel L) (h : IsChannel H)
    (fc : IsUniversallyCovariant N F) (lc : IsUniversallyCovariant N L)
    (hc : IsUniversallyCovariant N H) (t : ℝ)
    (ht : notError N F = t * notError N L + (1-t) * notError N H) (X : Sq (B N)) :
    F X = (t:ℂ) • L X + ((1-t:ℝ):ℂ) • H X := by
  have eq : F (ref N) = (t:ℂ) • L (ref N) + ((1-t:ℝ):ℂ) • H (ref N) := by
    rw [(formRef F f fc).1,(formRef L l lc).1,(formRef H h hc).1,ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have e (u : Ket) (hu : IsState u) :
      F (pureDensity (q N u)) = (t:ℂ) • L (pureDensity (q N u)) +
        ((1-t:ℝ):ℂ) • H (pureDensity (q N u)) := by
    obtain ⟨U,rfl⟩ := Rot.column u hu
    rw [applyCov F fc,applyCov L lc,applyCov H hc,eq,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  ext i j
  apply sub_eq_zero.mp
  refine Tomography.functional (entry F f i j - ((t:ℂ) • entry L l i j + ((1-t:ℝ):ℂ) • entry H h i j)) ?_ X
  intro u hu
  exact sub_eq_zero.mpr (congrArg (fun Y => Y i j) (e u hu))

lemma param (N : ℕ) (hn : 1 ≤ N) (F : T N) (f : IsChannel F)
    (fc : IsUniversallyCovariant N F) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ notError N F =
      t * notError N (lowerChannel N) + (1-t) * notError N (upperChannel N) := by
  let p := notError N F
  have up : p ≤ 1 := (formRef F f fc).2
  have lo : 1 / ((N:ℝ)+2) ≤ p := ((optimal_universal_not N hn).2.2.1 F f).2.2
  have h₁ : 0 < (N:ℝ)+1 := by positivity
  have h₂ : 0 < (N:ℝ)+2 := by positivity
  refine ⟨(p * (N+2)-1)/(N+1),div_nonneg (sub_nonneg.mpr ((div_le_iff₀ h₂).mp lo)) h₁.le,?_,?_⟩
  · rw [div_le_iff₀ h₁]
    nlinarith
  · rw [lowVal N hn,highVal]
    unfold p
    field_simp
    ring
end Spin

theorem solution (N : ℕ) (hN : 1 ≤ N) :
    (lowerIsometry N)ᴴ * lowerIsometry N = 1 ∧
    (upperIsometry N)ᴴ * upperIsometry N = 1 ∧
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, Matrix.det U.val = 1 →
      Matrix.kronecker U.val (symmetricAction (N - 1) U.val) * lowerIsometry N =
        lowerIsometry N * symmetricAction N U.val ∧
      Matrix.kronecker U.val (symmetricAction (N + 1) U.val) * upperIsometry N =
        upperIsometry N * symmetricAction N U.val) ∧
    IsChannel (lowerChannel N) ∧ IsUniversallyCovariant N (lowerChannel N) ∧
    IsChannel (upperChannel N) ∧ IsUniversallyCovariant N (upperChannel N) ∧
    (∀ (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      (lowerChannel N rho * A).trace =
        (rho * (lowerIsometry N)ᴴ * Matrix.kronecker A
          (1 : Matrix (SymmetricBasis (N - 1)) (SymmetricBasis (N - 1)) ℂ) * lowerIsometry N).trace ∧
      (upperChannel N rho * A).trace =
        (rho * (upperIsometry N)ᴴ * Matrix.kronecker A
          (1 : Matrix (SymmetricBasis (N + 1)) (SymmetricBasis (N + 1)) ℂ) * upperIsometry N).trace) ∧
    (∀ T : Superop (SymmetricBasis N) (Fin 2), IsChannel T → IsUniversallyCovariant N T →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (∀ rho, T rho = (t : ℂ) • lowerChannel N rho + ((1 - t : ℝ) : ℂ) • upperChannel N rho) ∧
        notError N T = t * notError N (lowerChannel N) +
          (1 - t) * notError N (upperChannel N)) := by
  have l : IsChannel (lowerChannel N) := Spin.valid _ (Spin.lowIso N hN)
  have h : IsChannel (upperChannel N) := Spin.valid _ (Spin.highIso N)
  have lc := Spin.lowCov N hN
  have hc := Spin.highCov N
  refine ⟨Spin.lowIso N hN,Spin.highIso N,?_,l,lc,h,hc,?_,?_⟩
  · intro U hu
    exact ⟨Spin.lowInt N hN U.val,by simpa only [hu,one_smul] using Spin.highInt N U.val⟩
  · intro X A
    exact ⟨Spin.traceDiscard _ X A,Spin.traceDiscard _ X A⟩
  · intro F f fc
    obtain ⟨t,ht,ht',he⟩ := Spin.param N hN F f fc
    exact ⟨t,ht,ht',Spin.mixture _ _ _ f l h fc lc hc t he,he⟩

end
