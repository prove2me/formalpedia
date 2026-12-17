-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.controlled_reference_block
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:35:34.337875+00:00
-- url     : https://prove2.me/submissions/8a6c9119-4fef-465a-bb97-225ec277e3ba

import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped ComplexOrder Matrix ComplexConjugate Kronecker
noncomputable section
namespace RefWire
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
abbrev M (X : Type*) := Matrix X X ℂ
lemma refBasis (v : EuclideanSpace ℂ I) (hv : IsState v) (o : I) :
    ∃ U : M I, U ∈ unitary _ ∧ ∀ x, U x o = v x := by
  have h : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  let e : I → ℂ := fun x => if x = o then 1 else 0
  let w := e - v.ofLp
  let a := 1 - v o
  have hn : star w ⬝ᵥ w = a + star a := by
    unfold w a
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,h]
    simp [e,dotProduct,apply_ite star]
    ring
  by_cases ha : a = 0
  · have hw : w = 0 := by
      apply (dotProduct_star_self_eq_zero).mp
      rw [hn,ha,star_zero,add_zero]
    have he : e = v.ofLp := sub_eq_zero.mp hw
    refine ⟨1,one_mem _,fun x => ?_⟩
    exact (congrFun he x)
  let A := vecMulVec w (star w)
  have hh : Aᴴ = A := by ext; simp [A,vecMulVec,mul_comm]
  have hp : A * A = (a + star a) • A := by
    unfold A
    rw [vecMulVec_mul_vecMulVec,hn]
    ext; simp [vecMulVec]; ring
  refine ⟨1 - (star a)⁻¹ • A,?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,hh,
      sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hp,Matrix.one_mul,Matrix.mul_one,
      star_inv₀,star_star,smul_smul]
    have hs : star a ≠ 0 := star_ne_zero.mpr ha
    match_scalars <;> field_simp; ring
  intro x
  have hw : w o = a := by simp [w,e,a]
  change e x - (star a)⁻¹ * (w x * star (w o)) = v x
  rw [hw,mul_comm (w x),← mul_assoc,inv_mul_cancel₀ (star_ne_zero.mpr ha),one_mul]
  simp [w]

variable (c : K → Bool)
def exch (x : (I × K) × I) : (I × K) × I :=
  if c x.1.2 then ((x.2,x.1.2),x.1.1) else x
def S : Matrix ((I × K) × I) ((I × K) × I) ℂ := Matrix.of fun x y => if x = exch c y then 1 else 0
def ins (v : EuclideanSpace ℂ I) : Matrix ((I × K) × I) (I × K) ℂ :=
  Matrix.of fun x y => if x.1 = y then v x.2 else 0
def P (v : EuclideanSpace ℂ I) : M (I × K) :=
  Matrix.of fun x y => if x.2 = y.2 then
    if c x.2 then pureDensity v x.1 y.1 else (1 : M I) x.1 y.1 else 0
def refl (v : EuclideanSpace ℂ I) : M (I × K) :=
  Matrix.of fun x y => if x.2 = y.2 then
    if c x.2 then sampleReflection v x.1 y.1 else (1 : M I) x.1 y.1 else 0
def fixPhase : M (I × K) := Matrix.diagonal fun x => if c x.2 then 1 else -1
omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
lemma twice (x : (I × K) × I) : exch c (exch c x) = x := by
  rcases x with ⟨⟨i,k⟩,j⟩
  cases h : c k <;> simp [exch,h]
lemma swap_mul {J : Type*} (M : Matrix ((I × K) × I) J ℂ) (x : (I × K) × I) (y : J) :
    (S c (I:=I) * M : Matrix ((I × K) × I) J ℂ) x y = M (exch c x) y := by
  have e (z : (I × K) × I) : x = exch c z ↔ z = exch c x :=
    ⟨fun h => by rw [h,twice c], fun h => by rw [h,twice c]⟩
  simp [S,Matrix.mul_apply,e]

lemma swap_facts : (S c (I := I))ᴴ = S c ∧ (S c (I := I)) * S c = 1 := by
  have e (x z : (I × K) × I) : x = exch c z ↔ z = exch c x :=
    ⟨fun h => by rw [h,twice c], fun h => by rw [h,twice c]⟩
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,S,Matrix.of_apply,e j i,apply_ite star,star_one,star_zero]
  ext i j
  rw [swap_mul]
  have inj := Function.Involutive.injective (twice c (I:=I))
  simp [S,inj.eq_iff,Matrix.one_apply]

lemma compress (v : EuclideanSpace ℂ I) (hv : IsState v) :
    (ins (K:=K) v)ᴴ * (S c * ins (K:=K) v : Matrix ((I × K) × I) (I × K) ℂ) = P c v := by
  have h : ∑ i, conj (v i) * v i = 1 := by
    change star v.ofLp ⬝ᵥ v.ofLp = 1
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  ext ⟨i,b⟩ ⟨j,d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (i,b)]
  · change (∑ k : I, conj (ins (K:=K) v ((i,b),k) (i,b)) * (S c * ins (K:=K) v : Matrix ((I × K) × I) (I × K) ℂ) ((i,b),k) (j,d)) = _
    simp_rw [swap_mul c (ins (K:=K) v)]
    cases hb : c b <;> by_cases e : b=d <;> by_cases f : i = j <;>
      simp [ins,P,exch,pureDensity,Matrix.one_apply,e,f,hb] <;> simp_all [mul_comm]
  · intro x _ hx
    simp [ins,hx]
  simp
lemma idem (v : EuclideanSpace ℂ I) (hv : IsState v) : P c v * P c v = P c v := by
  have hs : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
    simp [show ‖v‖ = 1 from hv]
  have hi : pureDensity v * pureDensity v = pureDensity v := by
    change vecMulVec v.ofLp (star v.ofLp) * vecMulVec v.ofLp (star v.ofLp) = _
    rw [vecMulVec_mul_vecMulVec,hs,one_smul]; rfl
  ext ⟨i,b⟩ ⟨j,d⟩
  by_cases e : b = d
  · subst d
    cases h : c b <;> simp [P,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,h]
    exact congrArg (fun B => B i j) hi
  simp [P,Matrix.mul_apply,Fintype.sum_prod_type,e]

def ideal (v : EuclideanSpace ℂ I) (θ : ℝ) : M (I × K) :=
  1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P c v
lemma fix_unitary : fixPhase c (I:=I) ∈ unitary _ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext ⟨i,b⟩ ⟨j,d⟩
  by_cases e : (i,b) = (j,d)
  · cases e
    cases h : c b <;> simp [fixPhase,Matrix.mul_diagonal,h]
  simp [fixPhase,Matrix.mul_diagonal,e]
lemma ideal_pow (v : EuclideanSpace ℂ I) (hv : IsState v) (θ : ℝ) (m : ℕ) :
    ideal c v θ ^ m =
      1 + (Complex.exp ((θ:ℂ) * Complex.I) ^ m - 1) • P c v := by
  have h : ideal c v θ = 1 + (Complex.exp ((θ:ℂ) * Complex.I) - 1) • P c v := by
    rw [ideal,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,h,pow_succ]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,
      idem c v hv]
    module

theorem correct_phase (v : EuclideanSpace ℂ I) (hv : IsState v) (m : ℕ) (hm : 1 ≤ m) :
    fixPhase c (I:=I) * (ideal c v (Real.pi / m)) ^ m =
      refl c v := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [ideal_pow c v hv,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    ← mul_assoc, mul_div_cancel₀ _ hn, Complex.exp_pi_mul_I]
  ext ⟨i,b⟩ ⟨j,d⟩
  rw [fixPhase,Matrix.diagonal_mul]
  by_cases e : b=d
  · subst d
    cases h : c b <;> by_cases f : i=j <;>
      simp [P,refl,sampleReflection,Matrix.one_apply,two_smul ℕ,h,f] <;> ring
  simp [P,refl,Matrix.one_apply,e]

def basisOp (U : M I) : M ((I × K) × I) := (1 : M (I × K)) ⊗ₖ U
def aligned (U : M I) := (basisOp (K:=K) U)ᴴ * S c * basisOp U
lemma alignedFacts (v : EuclideanSpace ℂ I) (hv : IsState v) (o : I)
    (U : M I) (hu : U ∈ unitary _) (hc : ∀ x, U x o = v x) :
    let z := fun x : I × K => (x,o)
    (aligned c U)ᴴ = aligned c U ∧ aligned c U * aligned c U = 1 ∧
      (aligned c U).submatrix z z = P c v := by
  intro z
  let A := basisOp (K:=K) U
  have h1 : Aᴴ * A = 1 := by
    unfold A basisOp
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,
      show Uᴴ * U = 1 from hu.1,one_kronecker_one]
  have h2 : A * Aᴴ = 1 := by
    unfold A basisOp
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,
      show U * Uᴴ = 1 from hu.2,one_kronecker_one]
  have h3 : A.submatrix id z = ins (K:=K) v := by
    ext x y
    simp [A,basisOp,z,Matrix.one_apply,hc,ins]
  change (Aᴴ * S c * A)ᴴ = _ ∧ (Aᴴ * S c * A) * (Aᴴ * S c * A) = 1 ∧
    (Aᴴ * S c * A).submatrix z z = P c v
  obtain ⟨hh,hp⟩ := swap_facts (I:=I) c
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh,← Matrix.mul_assoc]
    rfl
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A Aᴴ,h2,Matrix.one_mul,← Matrix.mul_assoc (S c) (S c),hp,Matrix.one_mul,h1]
  rw [← compress c v hv,← h3,conjTranspose_submatrix]
  have hx : (S c * A).submatrix id z = S c * A.submatrix id z := by
    exact submatrix_mul_equiv (S c) A id (Equiv.refl _) z |>.symm
  rw [← hx,Matrix.mul_assoc]
  exact (submatrix_mul_equiv Aᴴ (S c * A) z (Equiv.refl _) z).symm

def rot {X : Type*} [DecidableEq X] (θ : ℝ) (A : M X) : M X :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • A
lemma bridge (v : EuclideanSpace ℂ I) (o : I) (θ : ℝ)
    (U : M I) (hu : U ∈ unitary _) (hc : ∀ x, U x o = v x) (B : M (I × K)) :
    let z := fun x : I × K => (x,o)
    ((B ⊗ₖ (1 : M I)) * rot θ (aligned c U)).submatrix id z =
      ((B ⊗ₖ Uᴴ) * rot θ (S c)) * ins (K:=K) v := by
  intro z
  let A := basisOp (K:=K) U
  have h1 : Aᴴ * A = 1 := by
    unfold A basisOp
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,
      show Uᴴ * U = 1 from hu.1,one_kronecker_one]
  have h3 : A.submatrix id z = ins (K:=K) v := by
    ext x y
    simp [A,basisOp,z,Matrix.one_apply,hc,ins]
  have h4 : rot θ (aligned c U) = Aᴴ * rot θ (S c) * A := by
    simp only [rot,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_one,h1]
    rfl
  have h5 : (B ⊗ₖ (1 : M I)) * Aᴴ = B ⊗ₖ Uᴴ := by
    unfold A basisOp
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [h4,← Matrix.mul_assoc,← Matrix.mul_assoc,h5,← h3]
  exact (submatrix_mul_equiv _ A id (Equiv.refl _) z).symm
end RefWire
open RefWire
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem solution (c : K → Bool) (v : EuclideanSpace ℂ I) (hv : IsState v)
    (o : I) (m : ℕ) (hm : 1 ≤ m) :
    let D := I × K
    let z := fun x : D => (x,o)
    let θ := Real.pi / m
    let W : Matrix (D × I) (D × I) ℂ := Matrix.of fun x y =>
      if x = (if c y.1.2 then ((y.2,y.1.2),y.1.1) else y) then 1 else 0
    let E : Matrix (D × I) D ℂ := Matrix.of fun x y => if x.1 = y then v x.2 else 0
    let F : Matrix D D ℂ := Matrix.diagonal fun x => if c x.2 then 1 else -1
    let R : Matrix D D ℂ := Matrix.of fun x y => if x.2 = y.2 then
      if c x.2 then sampleReflection v x.1 y.1 else (1 : Matrix I I ℂ) x.1 y.1 else 0
    ∃ (U : Matrix I I ℂ) (S : Matrix (D × I) (D × I) ℂ),
      let P := S.submatrix z z
      U ∈ unitary _ ∧ (∀ x, U x o = v x) ∧ Sᴴ = S ∧ S * S = 1 ∧ P * P = P ∧
      F ∈ unitary _ ∧
      F * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P)^m = R ∧
      ∀ B : Matrix D D ℂ,
        ((B ⊗ₖ (1 : Matrix I I ℂ)) *
          ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S)).submatrix id z =
        ((B ⊗ₖ Uᴴ) * ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • W)) * E := by
  intro D z θ W E F R
  obtain ⟨U,hU,hc⟩ := refBasis v hv o
  obtain ⟨hh,h2,hp⟩ := alignedFacts c v hv o U hU hc
  refine ⟨U,aligned c U,?_⟩
  intro P
  have eq : P = RefWire.P c v := hp
  refine ⟨hU,hc,hh,h2,?_,fix_unitary c,?_,bridge c v o θ U hU hc⟩
  · rw [eq,idem c v hv]
  rw [eq]
  exact correct_phase c v hv m hm
