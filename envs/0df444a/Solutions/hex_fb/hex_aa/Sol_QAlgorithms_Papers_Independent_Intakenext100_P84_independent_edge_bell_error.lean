-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P84.independent_edge_bell_error
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T10:44:06.598131+00:00
-- url     : https://prove2.me/submissions/a9f00b71-7454-479a-9e37-f02c9329d716

import Definitions.hex_d9.hex_a6.Def_QAlgorithms_Papers_Independent_Intakenext100_P84
import Theorems.hex_d6.hex_c7.Thm_QAlgorithms_Papers_Independent_Renew46_P43_tensorPerturbation

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P84

open QAlgorithms

open scoped BigOperators Matrix Kronecker ComplexOrder

attribute [local instance] Classical.decEq

lemma sub_submatrix' {ι κ : Type*} (A B : Matrix ι ι ℂ) (r : κ → ι) :
    (A - B).submatrix r r = A.submatrix r r - B.submatrix r r := rfl

/-- Conjugation by a relabelling of the index type, as a star algebra homomorphism. -/
def reindexStarHom {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix κ κ ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
    map_star' := fun M => by
      ext i j
      simp [Matrix.coe_reindexAlgEquiv, Matrix.star_apply] }

lemma reindexStarHom_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (M : Matrix ι ι ℂ) : reindexStarHom e M = M.submatrix e e := by
  ext i j
  simp [reindexStarHom, Matrix.coe_reindexAlgEquiv]

lemma traceNorm_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    traceNorm (A.submatrix e e) = traceNorm A := by
  unfold traceNorm
  have h1 : (A.submatrix e e)ᴴ * A.submatrix e e = reindexStarHom e (Aᴴ * A) := by
    rw [reindexStarHom_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have hsa : IsSelfAdjoint (Aᴴ * A) := by
    simpa [Matrix.star_eq_conjTranspose] using IsSelfAdjoint.star_mul_self A
  have hcont : Continuous (reindexStarHom e) := by
    have : (reindexStarHom e : Matrix ι ι ℂ → Matrix κ κ ℂ) = fun M => M.submatrix e e := by
      funext M; exact reindexStarHom_apply e M
    rw [this]
    exact continuous_id.matrix_submatrix _ _
  rw [h1, ← StarAlgHom.map_cfc (reindexStarHom e) Real.sqrt (Aᴴ * A) (by fun_prop) hcont hsa (hsa.map _),
    reindexStarHom_apply]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => (cfc Real.sqrt (Aᴴ * A)) i i)

lemma isDensity_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℂ}
    (hA : IsDensityMatrix A) (e : κ ≃ ι) : IsDensityMatrix (A.submatrix e e) := by
  refine ⟨hA.1.submatrix e, ?_⟩
  rw [← hA.2]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

lemma isDensity_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι ι ℂ}
    {B : Matrix κ κ ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    IsDensityMatrix (A ⊗ₖ B) :=
  ⟨hA.1.kronecker hB.1, by rw [Matrix.trace_kronecker, hA.2, hB.2, one_mul]⟩

lemma edgeTensor_option {α : Type*} [Fintype α] {I : Option α → Type*}
    (rho : (o : Option α) → Matrix (I o) (I o) ℂ) :
    edgeTensor rho = (rho none ⊗ₖ edgeTensor (fun a => rho (some a))).submatrix
      Equiv.piOptionEquivProd Equiv.piOptionEquivProd := by
  ext x y
  simp [edgeTensor, Fintype.prod_option]

lemma edgeTensor_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) {I : β → Type*}
    (rho : (b : β) → Matrix (I b) (I b) ℂ) :
    (edgeTensor rho).submatrix (Equiv.piCongrLeft I e) (Equiv.piCongrLeft I e) =
      edgeTensor (fun a => rho (e a)) := by
  ext x y
  simp only [edgeTensor, Matrix.submatrix_apply]
  symm
  exact Fintype.prod_equiv e _ _ (fun a => by simp [Equiv.piCongrLeft_apply_apply])

lemma edgeTensor_empty_eq {I : PEmpty → Type*} [DecidableEq ((e : PEmpty) → I e)] (rho : (e : PEmpty) → Matrix (I e) (I e) ℂ) :
    edgeTensor rho = 1 := by
  ext x y
  have : x = y := Subsingleton.elim _ _
  subst this
  simp [edgeTensor]

lemma edgeTensor_empty {I : PEmpty → Type*} [Fintype ((e : PEmpty) → I e)]
    [DecidableEq ((e : PEmpty) → I e)] (rho : (e : PEmpty) → Matrix (I e) (I e) ℂ) :
    IsDensityMatrix (edgeTensor rho) := by
  rw [edgeTensor_empty_eq]
  exact ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one, Fintype.card_unique]⟩

section
universe u

/-- The induction claim: both tensor products are density matrices and the trace-norm error
of the tensor product is at most the sum of the edge errors. -/
def EdgeClaim (α : Type u) [Fintype α] : Prop :=
  ∀ (I : α → Type) [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (rho sigma : (a : α) → Matrix (I a) (I a) ℂ),
    (∀ a, IsDensityMatrix (rho a)) → (∀ a, IsDensityMatrix (sigma a)) →
    ∀ [Fintype ((a : α) → I a)] [DecidableEq ((a : α) → I a)],
    IsDensityMatrix (edgeTensor rho) ∧ IsDensityMatrix (edgeTensor sigma) ∧
      traceNorm (edgeTensor rho - edgeTensor sigma) ≤ ∑ a, traceNorm (rho a - sigma a)

lemma option_step {α : Type*} [Fintype α] {I : Option α → Type} [∀ o, Fintype (I o)]
    [∀ o, DecidableEq (I o)] [Fintype ((a : α) → I (some a))] [DecidableEq ((a : α) → I (some a))]
    [Fintype ((o : Option α) → I o)] [DecidableEq ((o : Option α) → I o)]
    (rho sigma : (o : Option α) → Matrix (I o) (I o) ℂ)
    (hr : IsDensityMatrix (rho none)) (hs : IsDensityMatrix (sigma none))
    (h1 : IsDensityMatrix (edgeTensor (fun a => rho (some a))))
    (h2 : IsDensityMatrix (edgeTensor (fun a => sigma (some a)))) :
    traceNorm (edgeTensor rho - edgeTensor sigma) ≤ traceNorm (rho none - sigma none) +
      traceNorm (edgeTensor (fun a => rho (some a)) - edgeTensor (fun a => sigma (some a))) := by
  rw [edgeTensor_option rho, edgeTensor_option sigma, ← sub_submatrix',
    traceNorm_submatrix_equiv]
  exact (Renew46.P43.tensorPerturbation _ _ _ _ hr hs h1 h2).1

theorem edgeClaim (α : Type u) [Fintype α] : EdgeClaim α := by
  refine Fintype.induction_empty_option (P := fun α _ => EdgeClaim α) ?_ ?_ ?_ α
  · intro α β _ e ih I _ _ rho sigma hr hs _ _
    let : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨h1, h2, h3⟩ := ih (fun a => I (e a)) (fun a => rho (e a)) (fun a => sigma (e a))
      (fun a => hr (e a)) (fun a => hs (e a))
    refine ⟨?_, ?_, ?_⟩
    · have := isDensity_submatrix_equiv h1 (Equiv.piCongrLeft I e).symm
      rw [← edgeTensor_equiv e, Matrix.submatrix_submatrix] at this
      simpa using this
    · have := isDensity_submatrix_equiv h2 (Equiv.piCongrLeft I e).symm
      rw [← edgeTensor_equiv e, Matrix.submatrix_submatrix] at this
      simpa using this
    · rw [← traceNorm_submatrix_equiv _ (Equiv.piCongrLeft I e), sub_submatrix',
        edgeTensor_equiv, edgeTensor_equiv, ← Equiv.sum_comp e]
      exact h3
  · intro I _ _ rho sigma hr hs _ _
    refine ⟨edgeTensor_empty rho, edgeTensor_empty sigma, ?_⟩
    simp [edgeTensor_empty_eq, traceNorm]
  · intro α _ ih I _ _ rho sigma hr hs _ _
    obtain ⟨h1, h2, h3⟩ := ih (fun a => I (some a)) (fun a => rho (some a))
      (fun a => sigma (some a)) (fun a => hr (some a)) (fun a => hs (some a))
    refine ⟨?_, ?_, ?_⟩
    · rw [edgeTensor_option]
      exact isDensity_submatrix_equiv (isDensity_kronecker (hr none) h1) _
    · rw [edgeTensor_option]
      exact isDensity_submatrix_equiv (isDensity_kronecker (hs none) h2) _
    · rw [Fintype.sum_option]
      exact (option_step rho sigma (hr none) (hs none) h1 h2).trans (by gcongr)
end

lemma isDensity_bell (k : ℕ) : IsDensityMatrix (pureDensity (maxEntangled k)) := by
  refine ⟨pureDensity_posSemidef _, ?_⟩
  have hc : ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℂ) * (starRingEnd ℂ) ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℂ) =
      (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, maxEntangled,
    Fintype.sum_prod_type]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    hc, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

attribute [local instance] Classical.propDecidable Classical.decEq

theorem independent_edge_bell_error' {E : Type*} [Fintype E]
    (m : E → ℕ)
    (rho : (e : E) → Matrix (Qubits (m e) × Qubits (m e))
      (Qubits (m e) × Qubits (m e)) ℂ)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon)
    (hrho : ∀ e, IsDensityMatrix (rho e))
    (hedge : ∀ e,
      traceNorm (rho e - pureDensity (maxEntangled (m e))) ≤ epsilon) :
    traceNorm (edgeTensor rho -
      edgeTensor (fun e => pureDensity (maxEntangled (m e)))) ≤
        (Fintype.card E : ℝ) * epsilon := by
  obtain ⟨-, -, h⟩ := edgeClaim E (fun e => Qubits (m e) × Qubits (m e)) rho
    (fun e => pureDensity (maxEntangled (m e))) hrho (fun e => isDensity_bell (m e))
  refine h.trans ?_
  calc ∑ e, traceNorm (rho e - pureDensity (maxEntangled (m e))) ≤ ∑ _e : E, epsilon :=
        Finset.sum_le_sum fun e _ => hedge e
    _ = (Fintype.card E : ℝ) * epsilon := by simp

end QAlgorithms.Papers.Independent.Intakenext100.P84

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P84

open scoped BigOperators

section
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {E : Type*} [Fintype E]
    (m : E → ℕ)
    (rho : (e : E) → Matrix (Qubits (m e) × Qubits (m e))
      (Qubits (m e) × Qubits (m e)) ℂ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hrho : ∀ e, IsDensityMatrix (rho e))
    (hedge : ∀ e,
      traceNorm (rho e - pureDensity (maxEntangled (m e))) ≤ epsilon) :
    traceNorm (edgeTensor rho -
      edgeTensor (fun e => pureDensity (maxEntangled (m e)))) ≤
        (Fintype.card E : ℝ) * epsilon :=
  independent_edge_bell_error' m rho epsilon hepsilon hrho hedge

end
