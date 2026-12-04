-- Prove2me | solution 1 for QuantumHMMR.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:23:36.188167+00:00
-- url     : https://prove2.me/submissions/76a20970-0a40-4c8c-b0cc-57e6ac970212

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_12.hex_8b.Def_QuantumHMMR_AdaptiveAlg
import Definitions.hex_0d.hex_e8.Def_QuantumHMMR_IsAcceptanceMatrix
universe u

section
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder ComplexConjugate

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.L41

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def nsq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

omit [DecidableEq ι] in
lemma nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq ι] in
lemma star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [dotProduct, nsq, Complex.ofReal_sum, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj']; push_cast; rfl

omit [DecidableEq ι] in
lemma qf_ctm {κ : Type*} [Fintype κ] (S : Matrix κ ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ ((Sᴴ * S) *ᵥ y) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma nsq_unitary {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    nsq (U *ᵥ v) = nsq v := by
  have h : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 := qf_ctm U v v
  rw [h, Matrix.one_mulVec, star_dot_self, star_dot_self] at h2
  exact_mod_cast h2.symm

omit [DecidableEq ι] in
lemma cs (x y : ι → ℂ) : ‖star x ⬝ᵥ y‖ ^ 2 ≤ nsq x * nsq y := by
  have h : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul]; simp
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma effect_bound {M : Matrix ι ι ℂ} (hM : IsEffect M) (x y : ι → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ^ 2 ≤ nsq x * nsq y := by
  obtain ⟨h1, h2⟩ := hM
  open scoped MatrixOrder in
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h1.nonneg
  open scoped MatrixOrder in
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h2.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS hR
  have key : ∀ v : ι → ℂ, nsq (S *ᵥ v) ≤ nsq v := by
    intro v
    have e : star v ⬝ᵥ ((Sᴴ * S) *ᵥ v) + star v ⬝ᵥ ((Rᴴ * R) *ᵥ v) = star v ⬝ᵥ v := by
      rw [← hS, ← hR, ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
    rw [qf_ctm, qf_ctm, star_dot_self, star_dot_self, star_dot_self] at e
    have e' : nsq (S *ᵥ v) + nsq (R *ᵥ v) = nsq v := by exact_mod_cast e
    linarith [nsq_nonneg (R *ᵥ v)]
  rw [hS, qf_ctm]
  exact (cs _ _).trans (mul_le_mul (key x) (key y) (nsq_nonneg _) (nsq_nonneg _))

lemma traceNorm_le_frob (L : Matrix ι ι ℂ) :
    traceNorm L ≤ Real.sqrt (Fintype.card ι * ∑ i, ∑ j, ‖L i j‖ ^ 2) := by
  have hH : (Lᴴ * L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
  have hP : (Lᴴ * L).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self L
  have h1 : traceNorm L = ∑ i, Real.sqrt (hH.eigenvalues i) := by
    unfold traceNorm
    rw [hH.cfc_eq, Matrix.IsHermitian.cfc]
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have h2 : ∑ i, hH.eigenvalues i = ∑ i, ∑ j, ‖L i j‖ ^ 2 := by
    have e := hH.trace_eq_sum_eigenvalues
    have e2 : (Lᴴ * L).trace = ((∑ i, ∑ j, ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      push_cast
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, RCLike.star_def, Complex.mul_conj']
    rw [e2] at e
    have := congrArg Complex.re e
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using this.symm
  rw [h1, ← h2]
  apply Real.le_sqrt_of_sq_le
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (hH.eigenvalues i))
  refine h3.trans (le_of_eq ?_)
  rw [Finset.card_univ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hP.eigenvalues_nonneg i)

/-! ### Expansion of the oracle calls -/

lemma ordProd_succ {k : ℕ} (F : Fin (k + 1) → Matrix ι ι ℂ) :
    orderedProd F = F (Fin.last k) * orderedProd (fun j : Fin k => F j.castSucc) := by
  unfold orderedProd
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp

lemma ordProd_sum {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (c : Fin k → J → ℂ) (N : Fin k → J → Matrix ι ι ℂ),
      orderedProd (fun j => ∑ p, c j p • N j p) =
        ∑ f : Fin k → J, (∏ j, c j (f j)) • orderedProd (fun j => N j (f j)) := by
  intro k
  induction k with
  | zero => intro c N; simp [orderedProd]
  | succ k ih =>
    intro c N
    rw [ordProd_succ, ih (fun j => c j.castSucc) (fun j => N j.castSucc)]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => J)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [smul_mul_smul_comm, ordProd_succ (fun j => N j ((Fin.snocEquiv fun _ => J) (p, f) j)),
      Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [mul_comm]

/-! ### The matrix units on the oracle register -/

variable {n m : ℕ}

def unit (m : ℕ) (p : Qubits n × Qubits n) : Matrix (Qubits (n + m)) (Qubits (n + m)) ℂ :=
  embedOp (Matrix.single p.1 p.2 1) (Fin.castAddEmb m)

lemma embedOp_expand (U : QMat n) :
    embedOp U (Fin.castAddEmb m) = ∑ p : Qubits n × Qubits n, U p.1 p.2 • unit m p := by
  ext y z
  rw [Matrix.sum_apply]
  simp only [unit, embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (y ∘ Fin.castAddEmb m, z ∘ Fin.castAddEmb m)]
    · rw [Matrix.single_apply_same, mul_one]
    · intro p _ hp
      rw [Matrix.single_apply_of_ne, mul_zero]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1 h2)
    · simp
  · simp

def splitEquiv (n m : ℕ) : Qubits (n + m) ≃ Qubits n × Qubits m :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitEquiv_symm_cast (x : Qubits n) (r : Qubits m) :
    ((splitEquiv n m).symm (x, r)) ∘ Fin.castAddEmb m = x := by
  funext i
  simp [splitEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

lemma splitEquiv_symm_nat (x : Qubits n) (r : Qubits m) (i : Fin m) :
    ((splitEquiv n m).symm (x, r)) (Fin.natAdd n i) = r i := by
  simp [splitEquiv, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]

lemma agree_iff (x x' : Qubits n) (r r' : Qubits m) :
    (∀ a : Fin (n + m), a ∉ Set.range (Fin.castAddEmb m) →
      (splitEquiv n m).symm (x, r) a = (splitEquiv n m).symm (x', r') a) ↔ r = r' := by
  constructor
  · intro h
    funext i
    have := h (Fin.natAdd n i) (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
    rwa [splitEquiv_symm_nat, splitEquiv_symm_nat] at this
  · rintro rfl a ha
    induction a using Fin.addCases with
    | left i => exact absurd ⟨i, rfl⟩ ha
    | right i => rw [splitEquiv_symm_nat, splitEquiv_symm_nat]

lemma unit_mulVec (p : Qubits n × Qubits n) (v : Qubits (n + m) → ℂ) (x : Qubits n)
    (r : Qubits m) :
    (unit m p *ᵥ v) ((splitEquiv n m).symm (x, r)) =
      if p.1 = x then v ((splitEquiv n m).symm (p.2, r)) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  simp only [unit, embedOp, Matrix.of_apply, agree_iff, splitEquiv_symm_cast, Matrix.single_apply,
    ite_mul, zero_mul, one_mul]
  by_cases h : p.1 = x
  · rw [if_pos h, Finset.sum_eq_single p.2]
    · rw [Finset.sum_eq_single r]
      · simp [h]
      · intro r' _ hr'; rw [if_neg (Ne.symm hr')]
      · simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun r' _ => ?_
      split_ifs with _ h2
      · exact absurd h2.2.symm hx'
      · rfl
      · rfl
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun r' _ => ?_
    split_ifs with _ h2
    · exact absurd h2.1 h
    · rfl
    · rfl

lemma sum_nsq_unit (v : Qubits (n + m) → ℂ) :
    ∑ p : Qubits n × Qubits n, nsq (unit m p *ᵥ v) = (2 : ℝ) ^ n * nsq v := by
  have hv : ∀ w : Qubits (n + m) → ℂ, nsq w = ∑ x : Qubits n, ∑ r : Qubits m,
      ‖w ((splitEquiv n m).symm (x, r))‖ ^ 2 := by
    intro w
    unfold nsq
    rw [← (splitEquiv n m).symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ p : Qubits n × Qubits n, nsq (unit m p *ᵥ v) =
      ∑ r : Qubits m, ‖v ((splitEquiv n m).symm (p.2, r))‖ ^ 2 := by
    intro p
    rw [hv, Finset.sum_eq_single p.1]
    · exact Finset.sum_congr rfl fun r _ => by rw [unit_mulVec, if_pos rfl]
    · intro x _ hx
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [unit_mulVec, if_neg (Ne.symm hx)]; simp
    · simp
  simp only [h1]
  rw [Fintype.sum_prod_type, hv v]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Finset.sum_comm]
  simp

lemma sum_nsq_ordProd (z : Qubits (n + m) → ℂ) :
    ∀ (k : ℕ) (B : Fin k → Matrix (Qubits (n + m)) (Qubits (n + m)) ℂ),
      (∀ j, B j ∈ Matrix.unitaryGroup (Qubits (n + m)) ℂ) →
      ∑ f : Fin k → Qubits n × Qubits n, nsq (orderedProd (fun j => unit m (f j) * B j) *ᵥ z)
        = ((2 : ℝ) ^ n) ^ k * nsq z := by
  intro k
  induction k with
  | zero => intro B _; simp [orderedProd]
  | succ k ih =>
    intro B hB
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Qubits n × Qubits n)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    have h : ∀ (f : Fin k → Qubits n × Qubits n),
        ∑ p, nsq (orderedProd (fun j => unit m ((Fin.snocEquiv fun _ => Qubits n × Qubits n) (p, f) j)
            * B j) *ᵥ z)
          = (2 : ℝ) ^ n * nsq (orderedProd (fun j => unit m (f j) * B j.castSucc) *ᵥ z) := by
      intro f
      rw [← nsq_unitary (hB (Fin.last k))
        (orderedProd (fun j => unit m (f j) * B j.castSucc) *ᵥ z), ← sum_nsq_unit]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ordProd_succ]
      simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun f _ => h f, ← Finset.mul_sum,
      ih (fun j => B j.castSucc) (fun j => hB _), pow_succ]
    ring

/-! ### The vectors `φ` -/

variable {n t : ℕ} (alg : AdaptiveAlg n t)

def phi (f : Fin t → Qubits n × Qubits n) : Qubits (n + alg.anc) → ℂ :=
  ((alg.A (Fin.last t) : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) *
    orderedProd (fun k : Fin t => unit alg.anc (f k) *
      (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)))
    *ᵥ (WithLp.ofLp (zeroKet (n + alg.anc)))

lemma nsq_zero (N : ℕ) : nsq (WithLp.ofLp (zeroKet N)) = 1 := by
  unfold nsq zeroKet ket
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma sum_nsq_phi : ∑ f, nsq (phi alg f) = ((2 : ℝ) ^ n) ^ t := by
  have h := sum_nsq_ordProd (n := n) (m := alg.anc) (WithLp.ofLp (zeroKet (n + alg.anc))) t
    (fun k => (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))
    (fun k => (alg.A k.castSucc).2)
  rw [nsq_zero, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold phi
  rw [← Matrix.mulVec_mulVec, nsq_unitary (alg.A (Fin.last t)).2]

lemma state_expand (U : QMat n) :
    WithLp.ofLp (adaptiveState alg U) =
      ∑ f : Fin t → Qubits n × Qubits n, (∏ j, U (f j).1 (f j).2) • phi alg f := by
  unfold adaptiveState act phi
  have : (fun k : Fin t => embedOp U (Fin.castAddEmb alg.anc) *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ))
      = fun k => ∑ p : Qubits n × Qubits n, U p.1 p.2 • (unit alg.anc p *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)) := by
    funext k
    rw [embedOp_expand, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul]
  rw [this, ordProd_sum t (fun _ p => U p.1 p.2) (fun k p => unit alg.anc p *
        (alg.A k.castSucc : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)),
    Finset.mul_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec]

variable (M : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ)

def Gm (a b a' b' : Fin t → Qubits n) : ℂ :=
  star (phi alg (fun i => (a i, b i))) ⬝ᵥ (M *ᵥ phi alg (fun i => (a' i, b' i)))

def Lam : Matrix ((Fin t → Qubits n) × (Fin t → Qubits n))
    ((Fin t → Qubits n) × (Fin t → Qubits n)) ℂ :=
  Matrix.of fun x y => Gm alg M x.1 y.1 x.2 y.2

def swap4 {α : Type*} : ((α × α) × (α × α)) ≃ ((α × α) × (α × α)) where
  toFun w := ((w.1.1, w.2.1), (w.1.2, w.2.2))
  invFun w := ((w.1.1, w.2.1), (w.1.2, w.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma frob_Lam (hM : IsEffect M) :
    ∑ x, ∑ y, ‖Lam alg M x y‖ ^ 2 ≤ (((2 : ℝ) ^ n) ^ t) ^ 2 := by
  let e : (Fin t → Qubits n × Qubits n) ≃ (Fin t → Qubits n) × (Fin t → Qubits n) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have h1 : ∑ x, ∑ y, ‖Lam alg M x y‖ ^ 2
      = ∑ f, ∑ g, ‖star (phi alg f) ⬝ᵥ (M *ᵥ phi alg g)‖ ^ 2 := by
    have : ∑ f, ∑ g, ‖star (phi alg f) ⬝ᵥ (M *ᵥ phi alg g)‖ ^ 2
        = ∑ p, ∑ q, ‖star (phi alg (e.symm p)) ⬝ᵥ (M *ᵥ phi alg (e.symm q))‖ ^ 2 := by
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun p _ => (e.symm.sum_comp _).symm
    rw [this, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← swap4.sum_comp]
    rfl
  have h2 : (∑ f, nsq (phi alg f)) = ((2 : ℝ) ^ n) ^ t := sum_nsq_phi alg
  rw [h1, ← h2, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => effect_bound hM _ _

lemma acceptProb_eq (hM : IsEffect M) (U : QMat n) :
    ((acceptProb alg M U : ℝ) : ℂ) =
      ∑ x, ∑ y, star (Lam alg M x y) *
        (qubitTensorPower t U x.1 y.1 * conj (qubitTensorPower t U x.2 y.2)) := by
  set ψ := WithLp.ofLp (adaptiveState alg U) with hψ
  have h1 : (M * pureDensity (adaptiveState alg U)).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
    have : pureDensity (adaptiveState alg U) = Matrix.vecMulVec ψ (star ψ) := by
      ext a b; rfl
    rw [this, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have hH : M.IsHermitian := hM.1.1
  have h2 : ((acceptProb alg M U : ℝ) : ℂ) = star ψ ⬝ᵥ (M *ᵥ ψ) := by
    unfold acceptProb effectProb
    rw [h1]
    have := hH.im_star_dotProduct_mulVec_self ψ
    exact Complex.ext (by simp) (by simpa using this.symm)
  rw [h2]
  let e : (Fin t → Qubits n × Qubits n) ≃ (Fin t → Qubits n) × (Fin t → Qubits n) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have h3 : ψ = ∑ p : (Fin t → Qubits n) × (Fin t → Qubits n),
      qubitTensorPower t U p.1 p.2 • phi alg (e.symm p) := by
    rw [hψ, state_expand, ← e.symm.sum_comp]
    rfl
  have h4 : star ψ ⬝ᵥ (M *ᵥ ψ) = ∑ p : (Fin t → Qubits n) × (Fin t → Qubits n),
      ∑ q : (Fin t → Qubits n) × (Fin t → Qubits n),
        conj (qubitTensorPower t U p.1 p.2) * qubitTensorPower t U q.1 q.2 *
          Gm alg M p.1 p.2 q.1 q.2 := by
    rw [h3, star_sum, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    rfl
  have hherm : ∀ a b a' b' : Fin t → Qubits n,
      star (Gm alg M a b a' b') = Gm alg M a' b' a b := by
    intro a b a' b'
    unfold Gm
    rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]
  rw [h4, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- reindex: (p, q) = ((a, b), (a', b')) ↦ ((x, x'), (y, y')) = ((a', a), (b', b))
  let σ : (((Fin t → Qubits n) × (Fin t → Qubits n)) × ((Fin t → Qubits n) × (Fin t → Qubits n)))
      ≃ (((Fin t → Qubits n) × (Fin t → Qubits n)) × ((Fin t → Qubits n) × (Fin t → Qubits n))) :=
    { toFun := fun w => ((w.2.1, w.1.1), (w.2.2, w.1.2))
      invFun := fun w => ((w.1.2, w.2.2), (w.1.1, w.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  conv_rhs => rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := w
  show conj (qubitTensorPower t U a b) * qubitTensorPower t U a' b' * Gm alg M a b a' b'
    = star (Gm alg M a' b' a b) * (qubitTensorPower t U a' b' * conj (qubitTensorPower t U a b))
  rw [hherm]
  ring

lemma norm_entry_le {U : QMat n} (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) (x y : Fin t → Qubits n) :
    ‖qubitTensorPower t U x y‖ ≤ 1 := by
  unfold qubitTensorPower
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => entry_norm_bound_of_unitary hU _ _

lemma isAcc (hM : IsEffect M) : IsAcceptanceMatrix alg M (Lam alg M) := by
  intro ν hν hU
  have hint : ∀ x y : (Fin t → Qubits n) × (Fin t → Qubits n), Integrable
      (fun U : QMat n => qubitTensorPower t U x.1 y.1 * conj (qubitTensorPower t U x.2 y.2)) ν := by
    intro x y
    refine Integrable.of_bound ?_ 1 ?_
    · have hc : ∀ a b : Fin t → Qubits n, Continuous fun U : QMat n => qubitTensorPower t U a b := by
        intro a b
        unfold qubitTensorPower
        exact continuous_finsetProd _ fun j _ => (continuous_apply _).comp (continuous_apply _)
      have : SecondCountableTopology (QMat n) :=
        inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))
      exact ((hc _ _).mul (Complex.continuous_conj.comp (hc _ _))).aestronglyMeasurable
    · filter_upwards [hU] with U hU
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_one₀ (norm_entry_le hU _ _) (norm_nonneg _) (norm_entry_le hU _ _)
  rw [← integral_complex_ofReal]
  simp only [acceptProb_eq alg M hM]
  rw [integral_finsetSum]
  swap
  · exact fun x _ => integrable_finsetSum _ fun y _ => (hint x y).const_mul _
  have hR : ((Lam alg M)ᴴ * balancedUnitaryMoment ν t).trace
      = ∑ x, ∑ y, star (Lam alg M x y) * balancedUnitaryMoment ν t x y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
  rw [hR]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hint x y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  rfl

end QuantumHMMR.Dev.L41

namespace QuantumHMMR

open QuantumHMMR.Dev.L41

theorem chk_lemma_4_1 (n t : ℕ) (alg : AdaptiveAlg n t)
    (M : Matrix (Qubits (n + alg.anc)) (Qubits (n + alg.anc)) ℂ) (hM : IsEffect M) :
    ∃ Λ : Matrix ((Fin t → Qubits n) × (Fin t → Qubits n))
        ((Fin t → Qubits n) × (Fin t → Qubits n)) ℂ,
      IsAcceptanceMatrix alg M Λ ∧ traceNorm Λ ≤ ((2 : ℝ) ^ n) ^ (2 * t) := by
  refine ⟨Lam alg M, isAcc alg M hM, ?_⟩
  refine (traceNorm_le_frob _).trans ?_
  have hc : (Fintype.card ((Fin t → Qubits n) × (Fin t → Qubits n)) : ℝ)
      = (((2 : ℝ) ^ n) ^ t) ^ 2 := by
    simp [Fintype.card_prod, sq]
  rw [hc]
  have h2 : ((2 : ℝ) ^ n) ^ (2 * t) = (((2 : ℝ) ^ n) ^ t) ^ 2 := by
    rw [← pow_mul ((2 : ℝ) ^ n) t, mul_comm t]
  rw [h2]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h3 : Real.sqrt (∑ x, ∑ y, ‖Lam alg M x y‖ ^ 2) ≤ ((2 : ℝ) ^ n) ^ t := by
    rw [Real.sqrt_le_left (by positivity)]
    exact frob_Lam alg M hM
  rw [sq (((2 : ℝ) ^ n) ^ t)]
  rw [← sq]
  calc ((2 : ℝ) ^ n) ^ t * Real.sqrt (∑ x, ∑ y, ‖Lam alg M x y‖ ^ 2)
      ≤ ((2 : ℝ) ^ n) ^ t * ((2 : ℝ) ^ n) ^ t := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (((2 : ℝ) ^ n) ^ t) ^ 2 := (sq _).symm

end QuantumHMMR

end
end

theorem solution : type_of% @QuantumHMMR.chk_lemma_4_1 := @QuantumHMMR.chk_lemma_4_1
