-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support21.P18.twirling_reduction
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:22:44.082964+00:00
-- url     : https://prove2.me/submissions/93e75ccd-09d4-494b-9249-a4d153f7f647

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
namespace Ch
open scoped MatrixOrder
open Matrix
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

end Ch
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

open scoped MatrixOrder
variable {m : ℕ}
abbrev K (N : ℕ) := Matrix (Fin 2) (B N) ℂ
def family (E : Fin m → K N) (U : G) (j : Fin m) := U.valᴴ * E j * symmetricAction N U.val
lemma famTP (E : Fin m → K N) (he : IsKrausFamily E) (U : G) : IsKrausFamily (family E U) := by
  let W := symmetricAction N U.val
  have h (j : Fin m) : (family E U j)ᴴ * family E U j = Wᴴ * ((E j)ᴴ * E j) * W := by
    simp only [family,conjTranspose_mul,conjTranspose_conjTranspose,W,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.val,show U.val * U.valᴴ = 1 from U.property.2,Matrix.one_mul]
  unfold IsKrausFamily at *
  simp_rw [h]
  rw [← Finset.sum_mul,← Finset.mul_sum,he,Matrix.mul_one,unit]

lemma rotated (E : Fin m → K N) (U : G) (X : Sq (B N)) :
    rotateGate N U (krausApply E) X = krausApply (family E U) X := by
  simp only [rotateGate,krausApply,conjSuperop,Finset.mul_sum,Finset.sum_mul,family,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

def choi (E : Fin m → K N) : Sq (B N × Fin 2) :=
  ∑ j, vecMulVec (fun p : B N × Fin 2 => E j p.2 p.1) (star (fun p : B N × Fin 2 => E j p.2 p.1))

lemma pos (E : Fin m → K N) : 0 ≤ choi E :=
  (Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)).nonneg

lemma tp (E : Fin m → K N) (he : IsKrausFamily E) : Ch.tp (choi E) = 1 := by
  unfold IsKrausFamily at he
  rw [← he]
  ext i j
  simp only [Ch.tp,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,choi,Matrix.sum_apply,
    vecMulVec_apply,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

lemma reads (E : Fin m → K N) (X : Sq (B N)) : Ch.read X (choi E) = krausApply E X := by
  ext x y
  simp only [Ch.read,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,choi,Matrix.sum_apply,
    vecMulVec_apply,Pi.star_apply,krausApply,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin m)))]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

local instance prob : IsProbabilityMeasure (Schur.unitaryHaar 2) := ⟨Measure.haarMeasure_self⟩
lemma avgInt (E : Fin m → K N) :
    Integrable (fun U => choi (family E U)) (Schur.unitaryHaar 2) := by
  have hc (i j : Fin 2) : Continuous (fun U : G => U.val i j) :=
    Continuous.matrix_elem continuous_subtype_val i j
  have hf (k : Fin m) (x : Fin 2) (y : B N) : Continuous (fun U : G => family E U k x y) := by
    simp only [family,symmetricAction,tensorRotation,qubitOperatorPower,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.submatrix_apply,
      QAlgorithms.Papers.Independent.Information100.P63.tensorPower]
    repeat' first | apply continuous_finsetSum; intro i _ | apply continuous_finsetProd; intro i _
                  | apply Continuous.mul | apply Continuous.star | exact hc _ _ | exact continuous_const
  have h : Continuous (fun U => choi (family E U)) := by
    apply continuous_matrix
    intro x y
    simp only [choi,Matrix.sum_apply,vecMulVec_apply,Pi.star_apply]
    exact continuous_finsetSum _ fun i _ => (hf i _ _).mul (hf i _ _).star
  simpa [IntegrableOn] using h.continuousOn.integrableOn_of_subset_isCompact isCompact_univ
    MeasurableSet.univ (Set.Subset.rfl) (measure_ne_top (Schur.unitaryHaar 2) Set.univ)

lemma rotInt (E : Fin m → K N) (X : Sq (B N)) :
    Integrable (fun U => rotateGate N U (krausApply E) X) (Schur.unitaryHaar 2) := by
  simp_rw [rotated,← reads]
  change Integrable ((Ch.read X).toContinuousLinearMap ∘ (fun U => choi (family E U))) _
  apply ContinuousLinearMap.integrable_comp
  exact avgInt E

lemma twirlCh (E : Fin m → K N) (he : IsKrausFamily E) : IsChannel (twirlGate N (krausApply E)) := by
  let Z := ∫ U, choi (family E U) ∂Schur.unitaryHaar 2
  have hp : 0 ≤ Z := integral_nonneg_of_ae (Eventually.of_forall fun _ => pos _)
  have ht : Ch.tp Z = 1 := by
    change Ch.tp.toContinuousLinearMap (∫ U, choi (family E U) ∂Schur.unitaryHaar 2) = 1
    rw [← ContinuousLinearMap.integral_comp_comm _ (avgInt E)]
    simpa using (show (∫ U, Ch.tp (choi (family E U)) ∂Schur.unitaryHaar 2) = 1 by
      simp [fun U => tp _ (famTP E he U)])
  have h : twirlGate N (krausApply E) = fun X => Ch.read X Z := by
    funext X
    change _ = (Ch.read X).toContinuousLinearMap (∫ U, choi (family E U) ∂Schur.unitaryHaar 2)
    rw [← ContinuousLinearMap.integral_comp_comm _ (avgInt E)]
    exact integral_congr_ae (Eventually.of_forall fun U => (rotated E U X).trans (reads _ X).symm)
  rw [h]
  exact Ch.channel Z hp ht
def out (V : G) : Sq (Fin 2) →ₗ[ℂ] Sq (Fin 2) where
  toFun X := conjSuperop V.valᴴ X
  map_add' X Y := by simp [conjSuperop,Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by simp [conjSuperop]

lemma cov (E : Fin m → K N) : IsUniversallyCovariant N (twirlGate N (krausApply E)) := by
  intro V
  funext X
  let Y := conjSuperop (symmetricAction N V.val) X
  have haar : (Schur.unitaryHaar 2).IsHaarMeasure := by unfold Schur.unitaryHaar; infer_instance
  have inst : (Schur.unitaryHaar 2).IsMulRightInvariant := by
    constructor
    intro g
    have hm : IsProbabilityMeasure ((Schur.unitaryHaar 2).map (· * g)) := by
      constructor
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ]
      simp
    apply Measure.isHaarMeasure_eq_of_isProbabilityMeasure
  change (out V).toContinuousLinearMap (∫ U, rotateGate N U (krausApply E) Y ∂Schur.unitaryHaar 2) =
    ∫ U, rotateGate N U (krausApply E) X ∂Schur.unitaryHaar 2
  rw [← ContinuousLinearMap.integral_comp_comm _ (rotInt E Y)]
  refine Eq.trans ?_ (integral_mul_right_eq_self (μ := Schur.unitaryHaar 2)
    (fun U => rotateGate N U (krausApply E) X) V)
  apply integral_congr_ae
  filter_upwards with U
  change conjSuperop V.valᴴ (rotateGate N U _ Y) = rotateGate N (U*V) _ X
  simp only [rotateGate,Y,conjSuperop,show (U*V).val=U.val*V.val from rfl,
    mult,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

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

lemma eqErr (U : G) (F : T N) : notError N (rotateGate N U F) = notError N F := by
  unfold notError
  congr 1
  ext r
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,actState U v hv,rotErr U F v⟩
  · rintro ⟨v,hv,rfl⟩
    refine ⟨_,actState U⁻¹ v hv,?_⟩
    change err F v = err (rotateGate N U F) _
    rw [rotErr,show act U.val (act (U⁻¹).val v) = v from ?_]
    change act U.val (act U.valᴴ v) = v
    simp only [act,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,show U.val * U.valᴴ = 1 from U.property.2,one_mulVec,WithLp.toLp_ofLp]

def overlap (u : Ket) : Sq (Fin 2) →ₗ[ℂ] ℂ where
  toFun X := (pureDensity u * X).trace
  map_add' X Y := by simp [Matrix.mul_add]
  map_smul' a X := by simp

lemma bound (E : Fin m → K N) :
    notError N (twirlGate N (krausApply E)) ≤ notError N (krausApply E) := by
  have hb : BddAbove (errorValues N (krausApply E)) := by
    have h : Continuous (err (krausApply E)) := by
      unfold err effectProb krausApply pureDensity symmetricQubitKet
      fun_prop
    apply ((isCompact_sphere (0 : Ket) 1).image h).bddAbove.mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,by simpa [Metric.mem_sphere,IsState] using hv,rfl⟩
  refine csSup_le ⟨_,ket 0,by simp [IsState,ket],rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  let X := pureDensity (symmetricQubitKet N v)
  let f := fun U => rotateGate N U (krausApply E) X
  let l := Complex.reCLM.comp ((overlap v).toContinuousLinearMap.restrictScalars ℝ)
  have hi : Integrable f (Schur.unitaryHaar 2) := rotInt E X
  change l (∫ U, f U ∂Schur.unitaryHaar 2) ≤ _
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  calc
    _ ≤ ∫ _ : G, notError N (krausApply E) ∂Schur.unitaryHaar 2 := by
      apply integral_mono_ae (l.integrable_comp hi) (integrable_const _)
      filter_upwards with U
      change err (rotateGate N U (krausApply E)) v ≤ _
      rw [rotErr]
      exact le_csSup hb ⟨_,actState U v hv,rfl⟩
    _ = _ := by simp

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

theorem solution (N : ℕ) (hN : 1 ≤ N)
    (T : Superop (SymmetricBasis N) (Fin 2)) (hT : IsChannel T) :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      IsChannel (rotateGate N U T) ∧ notError N (rotateGate N U T) = notError N T) ∧
    (∀ rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ,
      Integrable (fun U => rotateGate N U T rho) (Schur.unitaryHaar 2)) ∧
    IsChannel (twirlGate N T) ∧ IsUniversallyCovariant N (twirlGate N T) ∧
    notError N (twirlGate N T) ≤ notError N T ∧
    (IsUniversallyCovariant N T → ∀ psi phi : EuclideanSpace ℂ (Fin 2),
      IsState psi → IsState phi →
      effectProb (pureDensity psi) (T (pureDensity (symmetricQubitKet N psi))) =
        effectProb (pureDensity phi) (T (pureDensity (symmetricQubitKet N phi)))) := by
  obtain ⟨m,E,he,ht⟩ := hT
  have e : T = krausApply E := funext ht
  subst T
  refine ⟨fun U => ⟨⟨m,Rot.family E U,Rot.famTP E he U,Rot.rotated E U⟩,Rot.eqErr U _⟩,
    Rot.rotInt E,Rot.twirlCh E he,Rot.cov E,Rot.bound E,?_⟩
  intro hc u v hu hv
  exact (Rot.flat _ hc u hu).trans (Rot.flat _ hc v hv).symm

end
