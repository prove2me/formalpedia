-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap20.P16.entanglementAssisted_capacityBound
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-23T13:05:26.486497+00:00
-- url     : https://prove2.me/submissions/4aaa9dc4-8868-4f19-a103-415d7b890c22

import Theorems.hex_1b.hex_2f.Thm_TroppMatrixConcentration_ch8_entropy_joint_convex
import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_bb.hex_0d.Def_QAlgorithms_Papers_Independent_Gap48_P33
import Definitions.hex_0f.hex_55.Def_QAlgorithms_Papers_Independent_Dependency50_P19
import Definitions.hex_6e.hex_0b.Def_QAlgorithms_Papers_Independent_Information100_P08
import Definitions.hex_bf.hex_a0.Def_QAlgorithms_Papers_Independent_Gap20_P16


/-! X6 SSA library, part 1: star-algebra homomorphisms between matrix algebras commute with the
functional calculus; joint convexity of Tropp's relative entropy on arbitrary finite index types;
unitary invariance. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

variable {m n ι : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι]

lemma cont_hom (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) : Continuous φ :=
  LinearMap.continuous_of_finiteDimensional (φ.toAlgHom.toLinearMap)

lemma map_cfc_mat (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (f : ℝ → ℝ) (A : Matrix m m ℂ)
    (hA : A.IsHermitian) : φ (cfc f A) = cfc f (φ A) := by
  have hA' : IsSelfAdjoint A := hA
  have hφ : IsSelfAdjoint (φ A) := by
    rw [IsSelfAdjoint, ← map_star, hA'.star_eq]
  exact StarAlgHomClass.map_cfc φ f A (A.finite_real_spectrum.continuousOn f) (cont_hom φ) hA' hφ

/-- `M ↦ M ⊗ I`. -/
def kronR (n : Type*) [Fintype n] [DecidableEq n] : Matrix m m ℂ →⋆ₐ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix n n ℂ)
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := zero_kronecker _
  map_add' M N := add_kronecker _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [smul_kronecker, one_kronecker_one]
  map_star' M := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- `M ↦ I ⊗ M`. -/
def kronL (n : Type*) [Fintype n] [DecidableEq n] : Matrix m m ℂ →⋆ₐ[ℂ] Matrix (n × m) (n × m) ℂ where
  toFun M := (1 : Matrix n n ℂ) ⊗ₖ M
  map_one' := one_kronecker_one
  map_mul' M N := by rw [← mul_kronecker_mul, mul_one]
  map_zero' := kronecker_zero _
  map_add' M N := kronecker_add _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [kronecker_smul, one_kronecker_one]
  map_star' M := by
    simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

@[simp] lemma kronR_apply (M : Matrix m m ℂ) : kronR n M = M ⊗ₖ (1 : Matrix n n ℂ) := rfl
@[simp] lemma kronL_apply (M : Matrix m m ℂ) : kronL n M = (1 : Matrix n n ℂ) ⊗ₖ M := rfl

/-- reindexing as a star-algebra equivalence. -/
def reind (e : m ≃ n) : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ where
  toFun M := reindex e e M
  map_one' := by simp
  map_mul' M N := by simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' M N := by ext i j; simp
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    ext i j; simp [Matrix.one_apply]
  map_star' M := by
    simp [star_eq_conjTranspose, Matrix.reindex_apply, conjTranspose_submatrix]

@[simp] lemma reind_apply (e : m ≃ n) (M : Matrix m m ℂ) : reind e M = reindex e e M := rfl

lemma trace_reind (e : m ≃ n) (M : Matrix m m ℂ) : (reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma relEnt_reind (e : m ≃ n) (A H : Matrix m m ℂ) (hA : A.IsHermitian) (hH : H.IsHermitian) :
    ch8_relativeEntropy (reindex e e A) (reindex e e H) = ch8_relativeEntropy A H := by
  unfold ch8_relativeEntropy matrixLog
  have h1 := map_cfc_mat (reind e) Real.log A hA
  have h2 := map_cfc_mat (reind e) Real.log H hH
  simp only [reind_apply] at h1 h2
  rw [← h1, ← h2, ← trace_reind e]
  congr 2
  simp only [← reind_apply, ← map_mul, ← map_sub]

lemma posDef_reind (e : m ≃ n) {A : Matrix m m ℂ} (hA : A.PosDef) : (reindex e e A).PosDef := by
  rw [Matrix.reindex_apply]; exact hA.submatrix e.symm.injective

/-- Joint convexity of relative entropy on an arbitrary nonempty finite index type. -/
theorem joint_convex [Nonempty ι] :
    ConvexOn ℝ {P : Matrix ι ι ℂ × Matrix ι ι ℂ | P.1.PosDef ∧ P.2.PosDef}
      (fun P => ch8_relativeEntropy P.1 P.2) := by
  set e := Fintype.equivFin ι
  haveI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have hc := (ch8_entropy_joint_convex (d := Fintype.card ι))
  let L : (Matrix ι ι ℂ × Matrix ι ι ℂ) →ₗ[ℝ]
      (Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ×
        Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) :=
    LinearMap.prodMap ((reindexLinearEquiv ℂ ℂ e e).toLinearMap.restrictScalars ℝ)
      ((reindexLinearEquiv ℂ ℂ e e).toLinearMap.restrictScalars ℝ)
  have h := hc.comp_linearMap L
  have hset : L ⁻¹' {P | P.1.PosDef ∧ P.2.PosDef} =
      {P : Matrix ι ι ℂ × Matrix ι ι ℂ | P.1.PosDef ∧ P.2.PosDef} := by
    ext P
    simp only [Set.mem_preimage, Set.mem_setOf_eq, L, LinearMap.prodMap_apply,
      LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, reindexLinearEquiv_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have k1 := posDef_reind e.symm h1
      have k2 := posDef_reind e.symm h2
      simp only [reindex_apply, submatrix_submatrix, Equiv.symm_symm] at k1 k2
      simpa using And.intro k1 k2
    · rintro ⟨h1, h2⟩; exact ⟨posDef_reind e h1, posDef_reind e h2⟩
  rw [hset] at h
  refine h.congr fun P hP => ?_
  simp only [Function.comp_apply, L, LinearMap.prodMap_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, reindexLinearEquiv_apply]
  exact relEnt_reind e _ _ hP.1.isHermitian hP.2.isHermitian

/-- Finite Jensen form of joint convexity. -/
theorem jensen [Nonempty ι] {G : Type*} (s : Finset G) (w : G → ℝ) (hw : ∀ g ∈ s, 0 ≤ w g)
    (hw1 : ∑ g ∈ s, w g = 1) (A H : G → Matrix ι ι ℂ) (hA : ∀ g ∈ s, (A g).PosDef)
    (hH : ∀ g ∈ s, (H g).PosDef) :
    ch8_relativeEntropy (∑ g ∈ s, w g • A g) (∑ g ∈ s, w g • H g) ≤
      ∑ g ∈ s, w g * ch8_relativeEntropy (A g) (H g) := by
  have := (joint_convex (ι := ι)).map_sum_le hw hw1 (p := fun g => (A g, H g))
    (fun g hg => ⟨hA g hg, hH g hg⟩)
  have e1 : (∑ i ∈ s, w i • (A i, H i)).1 = ∑ g ∈ s, w g • A g := by simp [Prod.fst_sum]
  have e2 : (∑ i ∈ s, w i • (A i, H i)).2 = ∑ g ∈ s, w g • H g := by simp [Prod.snd_sum]
  rw [e1, e2] at this
  simpa only [smul_eq_mul] using this

/-- Unitary invariance of relative entropy. -/
lemma relEnt_unitary (U : unitary (Matrix ι ι ℂ)) (A H : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hH : H.IsHermitian) :
    ch8_relativeEntropy ((U : Matrix ι ι ℂ) * A * star (U : Matrix ι ι ℂ))
      ((U : Matrix ι ι ℂ) * H * star (U : Matrix ι ι ℂ)) = ch8_relativeEntropy A H := by
  set φ : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix ι ι ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ).toStarAlgHom
  have hφ : ∀ X, φ X = (U : Matrix ι ι ℂ) * X * star (U : Matrix ι ι ℂ) := fun X => rfl
  unfold ch8_relativeEntropy matrixLog
  rw [← hφ, ← hφ, ← map_cfc_mat φ _ _ hA, ← map_cfc_mat φ _ _ hH, ← map_sub φ (cfc _ A),
    ← map_mul, ← map_sub φ A H, ← map_sub, hφ]
  rw [Matrix.trace_mul_cycle]
  rw [show star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 from Unitary.star_mul_self_of_mem U.2,
    one_mul]

end X6SSA


/-! X6 SSA library, part 2: twirling the middle factor of `A × (B × C)` and monotonicity of
relative entropy under the partial trace over `B`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def sg (b : Bool) : ℂ := if b then 1 else -1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma star_sg (b : Bool) : star (sg b) = sg b := by cases b <;> simp [sg]

omit [Fintype B] in
lemma sg_sum [Fintype B] (u v : B) :
    ∑ s : B → Bool, sg (s u) * sg (s v) = if u = v then (2 : ℂ) ^ Fintype.card B else 0 := by
  split_ifs with h
  · subst h
    simp [sg_mul_self, Fintype.card_fun, Fintype.card_bool]
  · refine Finset.sum_involution (fun s _ => Function.update s v (!s v)) ?_ ?_ ?_ ?_
    · intro s _
      simp only [Function.update_of_ne h, Function.update_self]
      cases s v <;> cases s u <;> simp [sg]
    · intro s _ _ heq
      have := congrFun heq v
      simp only [Function.update_self] at this
      cases hs : s v <;> simp [hs] at this
    · intro s _; exact Finset.mem_univ _
    · intro s _
      ext w
      by_cases hw : w = v
      · subst hw; simp
      · simp [Function.update_of_ne hw]

/-- diagonal sign unitary acting on the middle factor. -/
def Dm (s : B → Bool) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  diagonal fun x => sg (s x.2.1)

lemma Dm_mul_self (s : B → Bool) : (Dm s : Matrix (A × (B × C)) _ ℂ) * Dm s = 1 := by
  simp [Dm, diagonal_mul_diagonal, sg_mul_self]

lemma Dm_star (s : B → Bool) : star (Dm s : Matrix (A × (B × C)) _ ℂ) = Dm s := by
  rw [Dm, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; funext x; exact star_sg _

lemma Dm_mem (s : B → Bool) : (Dm s : Matrix (A × (B × C)) _ ℂ) ∈ unitary _ := by
  rw [Unitary.mem_iff, Dm_star, Dm_mul_self]; exact ⟨rfl, rfl⟩

/-- cyclic shift of the middle factor. -/
def tau {N : ℕ} [NeZero N] (e : B ≃ Fin N) (k : Fin N) : A × (B × C) ≃ A × (B × C) :=
  Equiv.prodCongr (Equiv.refl A)
    (Equiv.prodCongr ((e.trans (Equiv.addRight k)).trans e.symm) (Equiv.refl C))

lemma tau_symm_apply {N : ℕ} [NeZero N] (e : B ≃ Fin N) (k : Fin N) (x : A × (B × C)) :
    (tau e k).symm x = (x.1, (e.symm (e x.2.1 - k), x.2.2)) := by
  simp [tau, Equiv.prodCongr, sub_eq_add_neg]; rfl

/-- one element of the twirling group. -/
def term {N : ℕ} [NeZero N] (e : B ≃ Fin N) (g : Fin N × (B → Bool))
    (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Dm g.2 * reindex (tau e g.1) (tau e g.1) M * Dm g.2

lemma term_apply {N : ℕ} [NeZero N] (e : B ≃ Fin N) (g : Fin N × (B → Bool))
    (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) (x y : A × (B × C)) :
    term e g M x y = sg (g.2 x.2.1) * sg (g.2 y.2.1) *
      M (x.1, (e.symm (e x.2.1 - g.1), x.2.2)) (y.1, (e.symm (e y.2.1 - g.1), y.2.2)) := by
  simp only [term, Dm, diagonal_mul, mul_diagonal, reindex_apply, submatrix_apply,
    tau_symm_apply]
  ring

/-- partial trace over the middle factor. -/
def trB (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × C) (A × C) ℂ :=
  of fun p q => ∑ b, M (p.1, (b, p.2)) (q.1, (b, q.2))

/-- the equivalence `(A × C) × B ≃ A × (B × C)`. -/
def eqv : (A × C) × B ≃ A × (B × C) where
  toFun z := (z.1.1, (z.2, z.1.2))
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv z := rfl
  right_inv x := rfl

/-- `N ↦ N ⊗ I_B` placed in the middle. -/
def midH : Matrix (A × C) (A × C) ℂ →⋆ₐ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  (reind (eqv (A := A) (B := B) (C := C))).comp (kronR B)

lemma midH_apply (N : Matrix (A × C) (A × C) ℂ) (x y : A × (B × C)) :
    midH N x y = if x.2.1 = y.2.1 then N (x.1, x.2.2) (y.1, y.2.2) else 0 := by
  show N (x.1, x.2.2) (y.1, y.2.2) * (1 : Matrix B B ℂ) x.2.1 y.2.1 = _
  rw [one_apply]
  split_ifs <;> simp

lemma twirl {N : ℕ} [NeZero N] (e : B ≃ Fin N) (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    ∑ g : Fin N × (B → Bool), term e g M = ((2 : ℂ) ^ Fintype.card B) • midH (trB M) := by
  ext x y
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, midH_apply]
  simp only [term_apply]
  have : ∀ k : Fin N, ∑ s : B → Bool, sg (s x.2.1) * sg (s y.2.1) *
      M (x.1, (e.symm (e x.2.1 - k), x.2.2)) (y.1, (e.symm (e y.2.1 - k), y.2.2)) =
      (if x.2.1 = y.2.1 then (2 : ℂ) ^ Fintype.card B else 0) *
      M (x.1, (e.symm (e x.2.1 - k), x.2.2)) (y.1, (e.symm (e y.2.1 - k), y.2.2)) := by
    intro k; rw [← sg_sum, Finset.sum_mul]
  simp only [this]
  split_ifs with h
  · rw [← Finset.mul_sum, smul_eq_mul]
    congr 1
    simp only [trB, of_apply, h]
    rw [← Equiv.sum_comp e.symm]
    exact (Equiv.sum_comp (Equiv.subLeft (e y.2.1))
      (fun j => M (x.1, (e.symm j, x.2.2)) (y.1, (e.symm j, y.2.2))))
  · simp

lemma term_posDef {N : ℕ} [NeZero N] (e : B ≃ Fin N) (g : Fin N × (B → Bool))
    {M : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hM : M.PosDef) : (term e g M).PosDef := by
  have h := (posDef_reind (tau e g.1) hM).mul_mul_conjTranspose_same (B := Dm g.2) (by
    intro u v huv
    have := congrArg (fun z => z ᵥ* Dm g.2) huv
    simpa [vecMul_vecMul, Dm_mul_self] using this)
  rwa [← star_eq_conjTranspose, Dm_star] at h

lemma term_relEnt {N : ℕ} [NeZero N] (e : B ≃ Fin N) (g : Fin N × (B → Bool))
    {M H : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hM : M.IsHermitian) (hH : H.IsHermitian) :
    ch8_relativeEntropy (term e g M) (term e g H) = ch8_relativeEntropy M H := by
  have h := relEnt_unitary (⟨Dm g.2, Dm_mem g.2⟩ : unitary (Matrix (A × (B × C)) (A × (B × C)) ℂ)) (reindex (tau e g.1) (tau e g.1) M)
    (reindex (tau e g.1) (tau e g.1) H) (by rw [reindex_apply]; exact hM.submatrix _)
    (by rw [reindex_apply]; exact hH.submatrix _)
  simp only [Dm_star] at h
  rw [term, term, h, relEnt_reind _ _ _ hM hH]

/-- Monotonicity of relative entropy under the partial trace over the middle factor, in the
form `D(trB ρ ⊗ I/|B|, trB σ ⊗ I/|B|) ≤ D(ρ, σ)`. -/
theorem mono_trB [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ch8_relativeEntropy (((Fintype.card B : ℝ)⁻¹) • midH (B := B) (trB ρ))
      (((Fintype.card B : ℝ)⁻¹) • midH (B := B) (trB σ)) ≤ ch8_relativeEntropy ρ σ := by
  set N := Fintype.card B
  haveI : NeZero N := ⟨Fintype.card_ne_zero⟩
  set e := Fintype.equivFin B
  set w : ℝ := ((N : ℝ) * 2 ^ N)⁻¹
  have hT : ∀ M : Matrix (A × (B × C)) (A × (B × C)) ℂ,
      ((N : ℝ)⁻¹) • midH (B := B) (trB M) = ∑ g : Fin N × (B → Bool), w • term e g M := by
    intro M
    rw [← Finset.smul_sum, twirl]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, w]
    push_cast
    field_simp
    rfl
  rw [hT, hT]
  have hw1 : ∑ _g : Fin N × (B → Bool), w = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, w]
    push_cast
    field_simp
    exact mul_div_cancel_left₀ (2 ^ N : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have := jensen (Finset.univ : Finset (Fin N × (B → Bool))) (fun _ => w)
    (fun _ _ => by positivity) hw1 (fun g => term e g ρ) (fun g => term e g σ)
    (fun g _ => term_posDef e g hρ) (fun g _ => term_posDef e g hσ)
  refine this.trans (le_of_eq ?_)
  simp only [term_relEnt e _ hρ.isHermitian hσ.isHermitian, ← Finset.sum_mul, hw1, one_mul]

end X6SSA


/-! X6 SSA library, part 3: strong subadditivity for positive-definite states,
`S(AC) + S(BC) - S(C) - S(ABC) ≥ 0` on `A × (B × C)`, in the form
`ent ρ_AC - ent ρ_C ≤ ent ρ - ent ρ_BC` with `ent M = Re tr (M log M)`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix MatrixOrder
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

/-- negative entropy `Re tr (M log M)` (nats). -/
def ent {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  (trace (M * cfc Real.log M)).re

section general
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma log_smul (N : Matrix n n ℂ) (hN : N.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • N) = algebraMap ℝ (Matrix n n ℂ) (Real.log c) + cfc Real.log N := by
  have hsa : IsSelfAdjoint N := hN.isHermitian
  have hpos := hN.isStrictlyPositive
  rw [← cfc_comp_smul c Real.log N (by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have := hpos.spectrum_pos hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_mul]
    positivity)]
  rw [← cfc_const (Real.log c) N, ← cfc_add N (fun _ => Real.log c) Real.log
    (by fun_prop) (by
      refine Real.continuousOn_log.mono fun x hx => ?_
      have := hpos.spectrum_pos hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact this.ne')]
  refine cfc_congr fun x hx => ?_
  have := hpos.spectrum_pos hx
  simp only [smul_eq_mul]
  rw [Real.log_mul hc.ne' this.ne']

lemma posDef_smul {N : Matrix n n ℂ} (hN : N.PosDef) {c : ℝ} (hc : 0 < c) : (c • N).PosDef := by
  have : c • N = (c : ℂ) • N := by ext i j; simp [Complex.real_smul]
  rw [this]; exact hN.smul (by exact_mod_cast hc)

lemma trace_smul_re (c : ℝ) (N : Matrix n n ℂ) : (trace (c • N)).re = c * (trace N).re := by
  rw [trace_smul]; simp [Complex.real_smul]

lemma trace_alg_mul_re (c : ℝ) (N : Matrix n n ℂ) :
    (trace (N * algebraMap ℝ (Matrix n n ℂ) c)).re = c * (trace N).re := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, trace_smul_re]

/-- relative entropy against a scaled image under a star-algebra homomorphism. -/
lemma relEnt_hom (ρ : Matrix n n ℂ) (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (M : Matrix m m ℂ)
    (hM : M.PosDef) (hφM : (φ M).PosDef) {c : ℝ} (hc : 0 < c) :
    ch8_relativeEntropy ρ (c • φ M) = ent ρ - Real.log c * (trace ρ).re -
      (trace (ρ * φ (cfc Real.log M))).re - (trace ρ).re + c * (trace (φ M)).re := by
  unfold ch8_relativeEntropy matrixLog ent
  rw [log_smul _ hφM hc, ← map_cfc_mat φ _ _ hM.isHermitian]
  simp only [mul_sub, mul_add, trace_sub, trace_add, Complex.sub_re, Complex.add_re,
    trace_alg_mul_re, trace_smul_re]
  ring

lemma ent_hom (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (M : Matrix m m ℂ)
    (hM : M.PosDef) (hφM : (φ M).PosDef) {c : ℝ} (hc : 0 < c) :
    ent (c • φ M) = c * (Real.log c * (trace (φ M)).re + (trace (φ (M * cfc Real.log M))).re) := by
  unfold ent
  rw [log_smul _ hφM hc, ← map_cfc_mat φ _ _ hM.isHermitian, smul_mul_assoc, trace_smul_re,
    mul_add, trace_add, Complex.add_re, trace_alg_mul_re, map_mul]

end general

section ptr
variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- partial trace over the first factor. -/
def trF (M : Matrix (P × Q) (P × Q) ℂ) : Matrix Q Q ℂ := of fun q q' => ∑ p, M (p, q) (p, q')

/-- the isometric embedding `x ↦ e_p ⊗ x`. -/
def V (p : P) : Matrix (P × Q) Q ℂ := of fun x q => if x.1 = p ∧ x.2 = q then 1 else 0

lemma V_conj (p : P) (M : Matrix (P × Q) (P × Q) ℂ) :
    (V p : Matrix (P × Q) Q ℂ)ᴴ * M * (V p : Matrix (P × Q) Q ℂ) = of fun q q' => M (p, q) (p, q') := by
  ext q q'
  simp only [mul_apply, conjTranspose_apply, V, of_apply]
  simp [Fintype.sum_prod_type, ite_and, apply_ite (starRingEnd ℂ), ite_mul]

lemma trF_eq (M : Matrix (P × Q) (P × Q) ℂ) : trF M = ∑ p, (V p : Matrix (P × Q) Q ℂ)ᴴ * M * (V p : Matrix (P × Q) Q ℂ) := by
  ext q q'
  simp only [trF, of_apply, V_conj, Matrix.sum_apply]

lemma trF_posDef [Nonempty P] {M : Matrix (P × Q) (P × Q) ℂ} (hM : M.PosDef) : (trF M).PosDef := by
  obtain ⟨p0⟩ := ‹Nonempty P›
  rw [trF_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  refine PosDef.add_posSemidef ?_ (posSemidef_sum _ fun p _ => hM.posSemidef.conjTranspose_mul_mul_same _)
  refine hM.conjTranspose_mul_mul_same fun u v huv => ?_
  funext q
  have := congrFun huv (p0, q)
  simpa [mulVec, dotProduct, V, Prod.ext_iff, Fintype.sum_prod_type, ite_and] using this

lemma trace_trF (M : Matrix (P × Q) (P × Q) ℂ) : trace (trF M) = trace M := by
  simp [trace, trF, Fintype.sum_prod_type]; exact Finset.sum_comm

lemma trace_kronL (L : Matrix Q Q ℂ) : trace (kronL P L) = Fintype.card P * trace L := by
  rw [kronL_apply, trace_kronecker, trace_one]

/-- `tr (ρ (1 ⊗ L)) = tr (trF ρ L)`. -/
lemma trace_mul_kronL (M : Matrix (P × Q) (P × Q) ℂ) (L : Matrix Q Q ℂ) :
    trace (M * kronL P L) = trace (trF M * L) := by
  simp only [trace, diag_apply, mul_apply, kronL_apply, kronecker_apply, one_apply, trF, of_apply,
    Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_eq, Finset.sum_mul, ite_mul, zero_mul]
  have h : ∀ (x : P) (x1 : Q), (∑ x2 : P, ∑ x3 : Q,
      if x2 = x then M (x, x1) (x2, x3) * (1 * L x3 x1) else 0) =
      ∑ x3, M (x, x1) (x, x3) * L x3 x1 := by
    intro x x1; rw [Finset.sum_comm]; simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

end ptr

section three
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- `A × (B × C) ≃ B × (A × C)`. -/
def swp : A × (B × C) ≃ B × (A × C) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

lemma trB_eq (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : trB M = trF (reindex swp swp M) := rfl

lemma trB_posDef [Nonempty B] {M : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hM : M.PosDef) :
    (trB M).PosDef := by
  rw [trB_eq]; exact trF_posDef (posDef_reind _ hM)

lemma trace_midH (N : Matrix (A × C) (A × C) ℂ) :
    trace (midH (B := B) N) = Fintype.card B * trace N := by
  simp only [midH, StarAlgHom.comp_apply, reind_apply, trace_reind, kronR_apply,
    trace_kronecker, trace_one]
  ring

lemma midH_posDef {N : Matrix (A × C) (A × C) ℂ} (hN : N.PosDef) : (midH (B := B) N).PosDef := by
  simp only [midH, StarAlgHom.comp_apply, reind_apply, kronR_apply]
  exact posDef_reind _ (hN.kronecker PosDef.one)

lemma kronL_posDef {Q : Type*} [Fintype Q] [DecidableEq Q] {N : Matrix Q Q ℂ} (hN : N.PosDef) :
    (kronL A N).PosDef := by
  rw [kronL_apply]; exact PosDef.one.kronecker hN

lemma trB_kronL (M : Matrix (B × C) (B × C) ℂ) : trB (kronL A M) = kronL A (trF M) := by
  ext x y
  simp [trB, trF, kronecker_apply, one_apply, Finset.mul_sum]

lemma trF_trB (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : trF (trB M) = trF (trF M) := by
  ext c c'
  simp only [trF, trB, of_apply]
  exact Finset.sum_comm

lemma natmul_re (k : ℕ) (z : ℂ) : ((k : ℂ) * z).re = k * z.re := by simp

lemma hom_rsmul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ) (c : ℝ) (X : Matrix m m ℂ) : φ (c • X) = c • φ X := by
  rw [← algebraMap_smul ℂ c X, map_smul, algebraMap_smul]

/-- Strong subadditivity for positive-definite states of trace one. -/
theorem ssa_posDef [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosDef) (htr : trace ρ = 1) :
    ent (trB ρ) - ent (trF (trF ρ)) ≤ ent ρ - ent (trF ρ) := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have h := mono_trB ρ (((Fintype.card A : ℝ)⁻¹) • kronL A (trF ρ)) hρ
    (posDef_smul (kronL_posDef (trF_posDef hρ)) (inv_pos.mpr hA))
  have hρBC := trF_posDef hρ
  have hρAC := trB_posDef (B := B) hρ
  have hρC := trF_posDef hρBC
  have tBC : (trace (trF ρ)).re = 1 := by rw [trace_trF, htr]; simp
  have tAC : (trace (trB ρ)).re = 1 := by rw [trB_eq, trace_trF, trace_reind, htr]; simp
  have tC : (trace (trF (trF ρ))).re = 1 := by rw [trace_trF, tBC]
  -- right-hand side
  have hR := relEnt_hom ρ (kronL A) (trF ρ) hρBC (kronL_posDef hρBC) (inv_pos.mpr hA)
  rw [trace_mul_kronL, trace_kronL, htr, natmul_re, tBC, Complex.one_re] at hR
  -- left-hand side
  have e2 : trB ((Fintype.card A : ℝ)⁻¹ • kronL A (trF ρ)) =
      (Fintype.card A : ℝ)⁻¹ • kronL A (trF (trF ρ)) := by
    rw [show trB ((Fintype.card A : ℝ)⁻¹ • kronL A (trF ρ)) =
        (Fintype.card A : ℝ)⁻¹ • trB (kronL A (trF ρ)) by
      ext x y; simp [trB, Finset.smul_sum], trB_kronL]
  rw [e2, hom_rsmul, smul_smul] at h
  set φ := (midH (A := A) (B := B) (C := C)).comp (kronL A)
  have hφ : ∀ N, midH (B := B) (kronL A N) = φ N := fun N => rfl
  rw [hφ] at h
  have hφC : (φ (trF (trF ρ))).PosDef := by
    rw [← hφ]; exact midH_posDef (kronL_posDef hρC)
  have hL := relEnt_hom (((Fintype.card B : ℝ))⁻¹ • midH (B := B) (trB ρ)) φ (trF (trF ρ)) hρC hφC
    (show 0 < (Fintype.card B : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹ by positivity)
  rw [hL, hR] at h
  have k1 : ent (((Fintype.card B : ℝ))⁻¹ • midH (B := B) (trB ρ)) =
      - Real.log (Fintype.card B) + ent (trB ρ) := by
    rw [ent_hom _ _ hρAC (midH_posDef hρAC) (inv_pos.mpr hB), trace_midH, trace_midH, natmul_re,
      natmul_re, tAC, Real.log_inv, ent]
    field_simp
  have k2 : (trace (((Fintype.card B : ℝ))⁻¹ • midH (B := B) (trB ρ))).re = 1 := by
    rw [trace_smul_re, trace_midH, natmul_re, tAC]
    field_simp
  have k3 : (trace (((Fintype.card B : ℝ))⁻¹ • midH (B := B) (trB ρ) *
      φ (cfc Real.log (trF (trF ρ))))).re = ent (trF (trF ρ)) := by
    rw [smul_mul_assoc, trace_smul_re, ← hφ, ← map_mul, trace_midH, trace_mul_kronL, ent,
      trF_trB, natmul_re]
    field_simp
  have k4 : (trace (φ (trF (trF ρ)))).re = Fintype.card B * Fintype.card A := by
    rw [← hφ, trace_midH, trace_kronL, ← mul_assoc, ← Nat.cast_mul, natmul_re, tC]
    push_cast; ring
  rw [k1, k2, k3, k4] at h
  rw [Real.log_mul (inv_pos.mpr hB).ne' (inv_pos.mpr hA).ne', Real.log_inv, Real.log_inv] at h
  have e5 : ((Fintype.card B : ℝ)⁻¹ * (Fintype.card A : ℝ)⁻¹) *
      ((Fintype.card B : ℝ) * Fintype.card A) = 1 := by field_simp
  have e6 : (Fintype.card A : ℝ)⁻¹ * Fintype.card A = 1 := by field_simp
  unfold ent at *
  linarith

end three
end X6SSA


/-! X6 SSA library, part 4: strong subadditivity for arbitrary density matrices
(`QAlgorithms.vnEntropy`, bits), by continuity from the positive-definite case. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix MatrixOrder
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix Filter Topology

section gen
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Re tr (M log M)` through the functional calculus of `x log x`. -/
def Hn (M : Matrix n n ℂ) : ℝ := (trace (cfc (fun x : ℝ => x * Real.log x) M)).re

lemma Hn_posDef {M : Matrix n n ℂ} (hM : M.PosDef) : Hn M = ent M := by
  have hpos := hM.isStrictlyPositive
  unfold Hn ent
  rw [cfc_mul (fun x : ℝ => x) Real.log M (by fun_prop) (by
      refine Real.continuousOn_log.mono fun x hx => ?_
      have := hpos.spectrum_pos hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact this.ne')]
  congr 3
  exact cfc_id' ℝ M hM.isHermitian

lemma vn_eq (M : Matrix n n ℂ) : QAlgorithms.vnEntropy M = - Hn M / Real.log 2 := by
  unfold QAlgorithms.vnEntropy Hn
  have : (fun x : ℝ => x * Real.logb 2 x) = fun x => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x; rw [Real.logb]; ring
  rw [this, cfc_const_mul (Real.log 2)⁻¹ (fun x : ℝ => x * Real.log x) M
    Real.continuous_mul_log.continuousOn, trace_smul_re]
  ring

lemma spec_density {M : Matrix n n ℂ} (hM : M.PosSemidef) (htr : M.trace = 1) :
    spectrum ℝ M ⊆ Set.Icc 0 1 := by
  intro x hx
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have h0 := hM.eigenvalues_nonneg
  refine ⟨h0 i, ?_⟩
  have hs := hM.1.trace_eq_sum_eigenvalues
  rw [htr] at hs
  have hs' : ∑ j, hM.1.eigenvalues j = 1 := by
    have := congrArg Complex.re hs
    simpa using this.symm
  rw [← hs']
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

lemma psd_rsmul {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • M).PosSemidef := by
  have : c • M = (c : ℂ) • M := by ext; simp [Complex.real_smul]
  rw [this]; exact hM.smul (by exact_mod_cast hc)

lemma cont_tr_re : Continuous fun M : Matrix n n ℂ => (trace M).re :=
  Complex.continuous_re.comp
    (LinearMap.continuous_of_finiteDimensional (traceLinearMap n ℂ ℂ))

lemma Hn_contOn : ContinuousOn (Hn : Matrix n n ℂ → ℝ)
    {a | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ Set.Icc 0 1} :=
  cont_tr_re.comp_continuousOn
    (continuousOn_cfc (Matrix n n ℂ) isCompact_Icc _ Real.continuous_mul_log.continuousOn)

end gen

section ptr
variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

lemma trF_psd {M : Matrix (P × Q) (P × Q) ℂ} (hM : M.PosSemidef) : (trF M).PosSemidef := by
  rw [trF_eq]
  exact posSemidef_sum _ fun p _ => hM.conjTranspose_mul_mul_same _

lemma trF_lin (a b : ℝ) (X Y : Matrix (P × Q) (P × Q) ℂ) :
    trF (a • X + b • Y) = a • trF X + b • trF Y := by
  ext i j; simp [trF, Finset.sum_add_distrib, Finset.mul_sum, Complex.real_smul]

end ptr

section three
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

lemma trB_psd {M : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hM : M.PosSemidef) :
    (trB M).PosSemidef := by
  rw [trB_eq]; exact trF_psd (by rw [reindex_apply]; exact hM.submatrix _)

lemma trB_lin (a b : ℝ) (X Y : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    trB (a • X + b • Y) = a • trB X + b • trB Y := by
  ext i j; simp [trB, Finset.sum_add_distrib, Finset.mul_sum, Complex.real_smul]

lemma dens_ok {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (htr : M.trace = 1) : M ∈ {a : Matrix n n ℂ | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ Set.Icc 0 1} :=
  ⟨hM.1, spec_density hM htr⟩

/-- Strong subadditivity in the `Hn` form for every density matrix. -/
theorem ssa_Hn [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    Hn (trB ρ) - Hn (trF (trF ρ)) - Hn ρ + Hn (trF ρ) ≤ 0 := by
  set N : ℝ := (Fintype.card (A × (B × C)) : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  set E : Matrix (A × (B × C)) (A × (B × C)) ℂ := N⁻¹ • (1 : Matrix _ _ ℂ)
  have hE : E.PosDef := posDef_smul PosDef.one (inv_pos.mpr hN)
  have htrE : trace E = 1 := by
    rw [trace_smul, trace_one]; simp only [N]
    rw [Complex.real_smul]; push_cast
    field_simp
  let path : ℝ → Matrix (A × (B × C)) (A × (B × C)) ℂ := fun t => (1 - t) • ρ + t • E
  have tr_path : ∀ t, trace (path t) = 1 := by
    intro t
    simp only [path, trace_add, trace_smul, htr, htrE, Complex.real_smul]
    push_cast; ring
  have psd_path : ∀ t ∈ Set.Icc (0 : ℝ) 1, (path t).PosSemidef := by
    intro t ht
    refine PosSemidef.add ?_ ?_
    · exact psd_rsmul hρ (sub_nonneg.mpr ht.2)
    · exact psd_rsmul hE.posSemidef ht.1
  have pd_path : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (path t).PosDef := by
    intro t ht
    have h1 : ((1 - t) • ρ).PosSemidef := psd_rsmul hρ (sub_pos.mpr ht.2).le
    exact PosDef.posSemidef_add h1 (posDef_smul hE ht.1)
  let F : ℝ → ℝ := fun t =>
    Hn (trB (path t)) - Hn (trF (trF (path t))) - Hn (path t) + Hn (trF (path t))
  have hF : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t ≤ 0 := by
    intro t ht
    have hp := pd_path t ht
    have := ssa_posDef (path t) hp (tr_path t)
    simp only [F]
    rw [Hn_posDef (trB_posDef hp), Hn_posDef (trF_posDef (trF_posDef hp)), Hn_posDef hp,
      Hn_posDef (trF_posDef hp)]
    linarith
  -- continuity of `F` on `[0,1]`
  have c_path : Continuous path := by fun_prop
  have c1 : Continuous fun t => trB (path t) := by
    simp only [path, trB_lin]; fun_prop
  have c2 : Continuous fun t => trF (path t) := by
    simp only [path, trF_lin]; fun_prop
  have c3 : Continuous fun t => trF (trF (path t)) := by
    simp only [path, trF_lin]; fun_prop
  have tr1 : ∀ t, trace (trB (path t)) = 1 := fun t => by
    rw [trB_eq, trace_trF, trace_reind, tr_path]
  have tr2 : ∀ t, trace (trF (path t)) = 1 := fun t => by rw [trace_trF, tr_path]
  have tr3 : ∀ t, trace (trF (trF (path t))) = 1 := fun t => by rw [trace_trF, tr2]
  have hFc : ContinuousOn F (Set.Icc 0 1) := by
    refine ((((Hn_contOn.comp c1.continuousOn fun t ht =>
      dens_ok (trB_psd (psd_path t ht)) (tr1 t)).sub
      (Hn_contOn.comp c3.continuousOn fun t ht =>
      dens_ok (trF_psd (trF_psd (psd_path t ht))) (tr3 t))).sub
      (Hn_contOn.comp c_path.continuousOn fun t ht =>
      dens_ok (psd_path t ht) (tr_path t))).add
      (Hn_contOn.comp c2.continuousOn fun t ht =>
      dens_ok (trF_psd (psd_path t ht)) (tr2 t)))
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
    have := (hFc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
      (show Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] 0 from
        mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self)
    exact this
  have h0 : F 0 ≤ 0 := le_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht => hF t ht)
  have hp0 : path 0 = ρ := by simp [path]
  simpa only [F, hp0] using h0

/-- Strong subadditivity `S(AC) + S(BC) - S(C) - S(ABC) ≥ 0` (von Neumann entropy in bits) for
every density matrix on `A × (B × C)`. -/
theorem ssa [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    0 ≤ QAlgorithms.vnEntropy (trB ρ) + QAlgorithms.vnEntropy (trF ρ) -
      QAlgorithms.vnEntropy (trF (trF ρ)) - QAlgorithms.vnEntropy ρ := by
  have h := ssa_Hn ρ hρ htr
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [vn_eq]
  rw [show -Hn (trB ρ) / Real.log 2 + -Hn (trF ρ) / Real.log 2 - -Hn (trF (trF ρ)) / Real.log 2 -
      -Hn ρ / Real.log 2 = -(Hn (trB ρ) - Hn (trF (trF ρ)) - Hn ρ + Hn (trF ρ)) / Real.log 2 by ring]
  exact div_nonneg (by linarith) hl.le

end three
end X6SSA


/-! X6 SSA library, part 5: reindexing invariance of `vnEntropy` and strong subadditivity
conditioned on the middle factor, `S(AB) + S(BC) - S(B) - S(ABC) ≥ 0`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

lemma vn_reind {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (M : Matrix m m ℂ) (hM : M.IsHermitian) :
    QAlgorithms.vnEntropy (reindex e e M) = QAlgorithms.vnEntropy M := by
  unfold QAlgorithms.vnEntropy
  have h := map_cfc_mat (reind e) (fun x : ℝ => x * Real.logb 2 x) M hM
  simp only [reind_apply] at h
  rw [← h, trace_reind]

section three
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- trace out the last factor. -/
def trC (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  of fun i j => ∑ k, M (i.1, (i.2, k)) (j.1, (j.2, k))

/-- trace out the second factor of a pair. -/
def trR {P Q : Type*} [Fintype Q] (M : Matrix (P × Q) (P × Q) ℂ) : Matrix P P ℂ :=
  of fun i j => ∑ k, M (i, k) (j, k)

/-- `A × (B × C) ≃ A × (C × B)`. -/
def swBC : A × (B × C) ≃ A × (C × B) where
  toFun x := (x.1, (x.2.2, x.2.1))
  invFun y := (y.1, (y.2.2, y.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strong subadditivity conditioned on the middle factor. -/
theorem ssa_mid [Nonempty A] [Nonempty B] [Nonempty C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    0 ≤ QAlgorithms.vnEntropy (trC ρ) + QAlgorithms.vnEntropy (trF ρ) -
      QAlgorithms.vnEntropy (trR (trF ρ)) - QAlgorithms.vnEntropy ρ := by
  set τ := reindex (swBC (A := A) (B := B) (C := C)) swBC ρ
  have hτ : τ.PosSemidef := by simp only [τ, reindex_apply]; exact hρ.submatrix _
  have htτ : trace τ = 1 := by simp only [τ]; rw [trace_reind, htr]
  have h := ssa τ hτ htτ
  have e1 : trB τ = trC ρ := by ext i j; rfl
  have e2 : trF τ = reindex (Equiv.prodComm B C) (Equiv.prodComm B C) (trF ρ) := by ext i j; rfl
  have e3 : trF (trF τ) = trR (trF ρ) := by ext i j; rfl
  rw [e1, e3, e2, vn_reind _ _ (trF_psd hρ).1] at h
  simp only [τ] at h
  rw [vn_reind _ _ hρ.1] at h
  exact h

end three
end X6SSA


/-! X6 SSA library, part 6: subadditivity `S(AB) ≤ S(A) + S(B)`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

lemma vn_one {u : Type*} [Fintype u] [DecidableEq u] : QAlgorithms.vnEntropy (1 : Matrix u u ℂ) = 0 := by
  unfold QAlgorithms.vnEntropy
  rw [show (1 : Matrix u u ℂ) = algebraMap ℝ (Matrix u u ℂ) 1 from (map_one _).symm,
    cfc_algebraMap]
  simp

/-- `ι × κ ≃ ι × (κ × Unit)`. -/
def addU {ι κ : Type*} : ι × κ ≃ ι × (κ × Unit) where
  toFun x := (x.1, (x.2, ()))
  invFun y := (y.1, y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ι ≃ ι × Unit`. -/
def addU1 {ι : Type*} : ι ≃ ι × Unit where
  toFun x := (x, ())
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Subadditivity of von Neumann entropy (bits). -/
theorem subadd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef)
    (htr : trace ρ = 1) :
    QAlgorithms.vnEntropy ρ ≤ QAlgorithms.vnEntropy (trR ρ) + QAlgorithms.vnEntropy (trF ρ) := by
  set τ := reindex (addU (ι := ι) (κ := κ)) addU ρ
  have hτ : τ.PosSemidef := by simp only [τ, reindex_apply]; exact hρ.submatrix _
  have htτ : trace τ = 1 := by simp only [τ]; rw [trace_reind, htr]
  have h := ssa τ hτ htτ
  have e1 : trB τ = reindex addU1 addU1 (trR ρ) := by ext i j; rfl
  have e2 : trF τ = reindex addU1 addU1 (trF ρ) := by ext i j; rfl
  have e3 : trF (trF τ) = 1 := by
    ext i j
    have : trF (trF τ) i j = trace ρ := by
      simp only [trF, of_apply, τ, reindex_apply, submatrix_apply, trace, diag_apply,
        Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [this, htr]; simp [one_apply]
  have hR : (trR ρ).IsHermitian := by
    have := trB_psd (B := κ) hτ
    rw [show trB τ = reindex addU1 addU1 (trR ρ) from e1] at this
    have h2 := this.1.submatrix addU1
    simpa [reindex_apply] using h2
  rw [e3, e1, e2, vn_one, vn_reind _ _ hR, vn_reind _ _ (trF_psd hρ).1] at h
  simp only [τ] at h
  rw [vn_reind _ _ hρ.1] at h
  linarith

end X6SSA


/-! X6 SSA library, part 7: marginals along abstract coordinate splittings `Ω ≃ K × F`, their
comparison, and strong subadditivity for a four-part splitting `Ω ≃ (A × (B × C)) × D`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open TroppMatrixConcentration Matrix

/-- marginal on `K` along a splitting `Φ : Ω ≃ K × F`. -/
def marg {Ω K F : Type*} [Fintype F] (Φ : Ω ≃ K × F) (ρ : Matrix Ω Ω ℂ) : Matrix K K ℂ :=
  trR (reindex Φ Φ ρ)

lemma marg_psd {Ω K F : Type*} [Fintype F] [Fintype K] [DecidableEq K] [DecidableEq F]
    (Φ : Ω ≃ K × F) {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) : (marg Φ ρ).PosSemidef := by
  have h : marg Φ ρ = trF (reindex (Φ.trans (Equiv.prodComm K F)) (Φ.trans (Equiv.prodComm K F)) ρ) := by
    ext i j; rfl
  rw [h]; exact trF_psd (by rw [reindex_apply]; exact hρ.submatrix _)

lemma marg_trace {Ω K F : Type*} [Fintype Ω] [Fintype F] [Fintype K]
    (Φ : Ω ≃ K × F) (ρ : Matrix Ω Ω ℂ) : trace (marg Φ ρ) = trace ρ := by
  classical
  have h : trace (marg Φ ρ) = trace (reindex Φ Φ ρ) := by
    simp only [marg, trR, trace, diag_apply, of_apply, Fintype.sum_prod_type]
  rw [h, trace_reind]

/-- Two splittings that keep the same information give the same marginal up to reindexing. -/
lemma marg_transport {Ω K₁ F₁ K₂ F₂ : Type*} [Fintype F₁] [Fintype F₂]
    (Φ₁ : Ω ≃ K₁ × F₁) (Φ₂ : Ω ≃ K₂ × F₂) [Nonempty K₁] [Nonempty F₁]
    (h1 : ∀ ω ω', (Φ₁ ω).1 = (Φ₁ ω').1 ↔ (Φ₂ ω).1 = (Φ₂ ω').1)
    (h2 : ∀ ω ω', (Φ₁ ω).2 = (Φ₁ ω').2 ↔ (Φ₂ ω).2 = (Φ₂ ω').2) (ρ : Matrix Ω Ω ℂ) :
    ∃ κ : K₁ ≃ K₂, marg Φ₂ ρ = reindex κ κ (marg Φ₁ ρ) := by
  obtain ⟨k0⟩ := ‹Nonempty K₁›
  obtain ⟨z0⟩ := ‹Nonempty F₁›
  let f : K₁ → K₂ := fun k => (Φ₂ (Φ₁.symm (k, z0))).1
  let g : F₁ → F₂ := fun z => (Φ₂ (Φ₁.symm (k0, z))).2
  have kf : ∀ ω, (Φ₂ ω).1 = f (Φ₁ ω).1 := by
    intro ω
    refine ((h1 _ _).mp ?_).symm
    simp
  have kg : ∀ ω, (Φ₂ ω).2 = g (Φ₁ ω).2 := by
    intro ω
    refine ((h2 _ _).mp ?_).symm
    simp
  have fb : Function.Bijective f := by
    constructor
    · intro k k' hk
      have := (h1 (Φ₁.symm (k, z0)) (Φ₁.symm (k', z0))).mpr hk
      simpa using this
    · intro k₂
      have hF₂ : Nonempty F₂ := ⟨(Φ₂ (Φ₁.symm (k0, z0))).2⟩
      obtain ⟨z2⟩ := hF₂
      refine ⟨(Φ₁ (Φ₂.symm (k₂, z2))).1, ?_⟩
      rw [← kf]; simp
  have gb : Function.Bijective g := by
    constructor
    · intro z z' hz
      have := (h2 (Φ₁.symm (k0, z)) (Φ₁.symm (k0, z'))).mpr hz
      simpa using this
    · intro z₂
      obtain ⟨k2⟩ : Nonempty K₂ := ⟨f k0⟩
      refine ⟨(Φ₁ (Φ₂.symm (k2, z₂))).2, ?_⟩
      rw [← kg]; simp
  let κ := Equiv.ofBijective f fb
  let lam := Equiv.ofBijective g gb
  have key : ∀ k z, Φ₂.symm (κ k, lam z) = Φ₁.symm (k, z) := by
    intro k z
    apply Φ₂.injective
    rw [Equiv.apply_symm_apply, Prod.ext_iff, kf, kg]
    simp [κ, lam]
  refine ⟨κ, ?_⟩
  ext x y
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply]
  rw [← Equiv.sum_comp lam]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hx : x = κ (κ.symm x) := (κ.apply_symm_apply x).symm
  have hy : y = κ (κ.symm y) := (κ.apply_symm_apply y).symm
  conv_lhs => rw [hx, hy, key, key]

lemma vn_marg_eq {Ω K₁ F₁ K₂ F₂ : Type*} [Fintype F₁] [Fintype F₂] [Fintype K₁] [Fintype K₂]
    [DecidableEq K₁] [DecidableEq K₂] [DecidableEq F₁]
    (Φ₁ : Ω ≃ K₁ × F₁) (Φ₂ : Ω ≃ K₂ × F₂) [Nonempty K₁] [Nonempty F₁]
    (h1 : ∀ ω ω', (Φ₁ ω).1 = (Φ₁ ω').1 ↔ (Φ₂ ω).1 = (Φ₂ ω').1)
    (h2 : ∀ ω ω', (Φ₁ ω).2 = (Φ₁ ω').2 ↔ (Φ₂ ω).2 = (Φ₂ ω').2) {ρ : Matrix Ω Ω ℂ}
    (hρ : ρ.PosSemidef) :
    QAlgorithms.vnEntropy (marg Φ₂ ρ) = QAlgorithms.vnEntropy (marg Φ₁ ρ) := by
  obtain ⟨κ, hκ⟩ := marg_transport Φ₁ Φ₂ h1 h2 ρ
  rw [hκ, vn_reind _ _ (marg_psd Φ₁ hρ).1]

section four
variable {A B C D : Type*}

def r21 : (A × (B × C)) × D ≃ (A × C) × (B × D) where
  toFun x := ((x.1.1, x.1.2.2), (x.1.2.1, x.2))
  invFun y := ((y.1.1, (y.2.1, y.1.2)), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def r31 : (A × (B × C)) × D ≃ (B × C) × (A × D) where
  toFun x := (x.1.2, (x.1.1, x.2))
  invFun y := ((y.2.1, y.1), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def r1 : (A × (B × C)) × D ≃ C × ((A × B) × D) where
  toFun x := (x.1.2.2, ((x.1.1, x.1.2.1), x.2))
  invFun y := ((y.2.1.1, (y.2.1.2, y.1)), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D]

/-- SSA for a four-part splitting: `S(AC) + S(BC) - S(C) - S(ABC) ≥ 0`, the `D` part discarded. -/
theorem ssa_split {Ω : Type*} [Fintype Ω] [Nonempty A] [Nonempty B] [Nonempty C]
    (Φ : Ω ≃ (A × (B × C)) × D) (ρ : Matrix Ω Ω ℂ) (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    0 ≤ QAlgorithms.vnEntropy (marg (Φ.trans r21) ρ) +
      QAlgorithms.vnEntropy (marg (Φ.trans r31) ρ) -
      QAlgorithms.vnEntropy (marg (Φ.trans r1) ρ) - QAlgorithms.vnEntropy (marg Φ ρ) := by
  have h := ssa (marg Φ ρ) (marg_psd Φ hρ) (by rw [marg_trace, htr])
  have e1 : trB (marg Φ ρ) = marg (Φ.trans r21) ρ := by
    ext i j
    simp only [trB, marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type]
    rfl
  have e2 : trF (marg Φ ρ) = marg (Φ.trans r31) ρ := by
    ext i j
    simp only [trF, marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type]
    rfl
  have e3 : trF (trF (marg Φ ρ)) = marg (Φ.trans r1) ρ := by
    ext i j
    simp only [trF, marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  rw [e3, e1, e2] at h
  exact h

end four
end X6SSA


/-! X6 SSA library, part 8: `S(M Mᴴ) = S(Mᴴ M)` for rectangular `M`, hence complementary
marginals of a pure state have equal entropy. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix
noncomputable section
namespace X6SSA
open Matrix Polynomial

lemma roots_prod {κ : Type*} [Fintype κ] (ν : κ → ℂ) :
    (∏ j, (X - C (ν j))).roots = Multiset.map ν Finset.univ.val := by
  rw [Finset.prod_eq_multiset_prod]
  have : Multiset.map (fun j => X - C (ν j)) Finset.univ.val =
      Multiset.map (fun a => X - C a) (Multiset.map ν Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

lemma sum_of_prod_eq {κ κ' : Type*} [Fintype κ] [Fintype κ'] (ν : κ → ℂ) (ν' : κ' → ℂ)
    (h : ∏ j, (X - C (ν j)) = ∏ j, (X - C (ν' j))) (g : ℂ → ℝ) :
    ∑ j, g (ν j) = ∑ j, g (ν' j) := by
  have h1 := congrArg Polynomial.roots h
  rw [roots_prod, roots_prod] at h1
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have a1 : Multiset.map (fun j => g (ν j)) Finset.univ.val =
      Multiset.map g (Multiset.map ν Finset.univ.val) := by rw [Multiset.map_map]; rfl
  have a2 : Multiset.map (fun j => g (ν' j)) Finset.univ.val =
      Multiset.map g (Multiset.map ν' Finset.univ.val) := by rw [Multiset.map_map]; rfl
  rw [a1, a2, h1]

lemma vn_eig {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    QAlgorithms.vnEntropy A = ∑ i, -(hA.eigenvalues i * Real.logb 2 (hA.eigenvalues i)) := by
  unfold QAlgorithms.vnEntropy
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, Matrix.trace_diagonal,
    Complex.re_sum, ← Finset.sum_neg_distrib]
  simp

/-- `S(M Mᴴ) = S(Mᴴ M)`. -/
theorem vn_mul_conj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : QAlgorithms.vnEntropy (M * Mᴴ) = QAlgorithms.vnEntropy (Mᴴ * M) := by
  have hP : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  have hQ : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  rw [vn_eig hP, vn_eig hQ]
  let g : ℂ → ℝ := fun z => -(z.re * Real.logb 2 z.re)
  let ν : Fin (Fintype.card n) ⊕ m → ℂ := Sum.elim (fun _ => 0) fun i => (hP.eigenvalues i : ℂ)
  let ν' : Fin (Fintype.card m) ⊕ n → ℂ := Sum.elim (fun _ => 0) fun i => (hQ.eigenvalues i : ℂ)
  have hprod : ∏ j, (X - C (ν j)) = ∏ j, (X - C (ν' j)) := by
    simp only [ν, ν', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, map_zero, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e1 := hP.charpoly_eq
    have e2 := hQ.charpoly_eq
    have := charpoly_mul_comm' Mᴴ M
    have c1 : (∏ i, (X - C ((hP.eigenvalues i : ℝ) : ℂ))) = (M * Mᴴ).charpoly := by
      rw [e1]; rfl
    have c2 : (∏ i, (X - C ((hQ.eigenvalues i : ℝ) : ℂ))) = (Mᴴ * M).charpoly := by
      rw [e2]; rfl
    rw [c1, c2]
    exact this.symm
  have := sum_of_prod_eq ν ν' hprod g
  simp only [ν, ν', g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.zero_re,
    zero_mul, neg_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_re] at this
  exact this

lemma vn_transpose {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n ℂ}
    (hN : N.IsHermitian) : QAlgorithms.vnEntropy Nᵀ = QAlgorithms.vnEntropy N := by
  have hT : Nᵀ.IsHermitian := hN.transpose
  rw [vn_eig hT, vn_eig hN]
  have hprod : ∏ j, (X - C ((hT.eigenvalues j : ℝ) : ℂ)) = ∏ j, (X - C ((hN.eigenvalues j : ℝ) : ℂ)) := by
    have e1 := hT.charpoly_eq
    have e2 := hN.charpoly_eq
    have c1 : (∏ i, (X - C ((hT.eigenvalues i : ℝ) : ℂ))) = Nᵀ.charpoly := by rw [e1]; rfl
    have c2 : (∏ i, (X - C ((hN.eigenvalues i : ℝ) : ℂ))) = N.charpoly := by rw [e2]; rfl
    rw [c1, c2, charpoly_transpose]
  have := sum_of_prod_eq _ _ hprod (fun z => -(z.re * Real.logb 2 z.re))
  simpa using this

/-- complementary marginals of a pure state have equal entropy. -/
theorem vn_pure_marginals {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ψ : EuclideanSpace ℂ (m × n)) :
    QAlgorithms.vnEntropy (trR (QAlgorithms.pureDensity ψ)) =
      QAlgorithms.vnEntropy (trF (QAlgorithms.pureDensity ψ)) := by
  let M : Matrix m n ℂ := of fun x y => ψ (x, y)
  have e1 : trR (QAlgorithms.pureDensity ψ) = M * Mᴴ := by
    ext x x'; simp [trR, QAlgorithms.pureDensity, M, mul_apply]
  have e2 : trF (QAlgorithms.pureDensity ψ) = (Mᴴ * M)ᵀ := by
    ext y y'; simp [trF, QAlgorithms.pureDensity, M, mul_apply, mul_comm]
  rw [e1, e2, vn_transpose (isHermitian_conjTranspose_mul_self M), vn_mul_conj]

end X6SSA


/-! X6 channel library, part 1: entropies of complementary marginals of pure states along
abstract splittings, subadditivity along splittings, and the two-channel Stinespring vector
`lam Ψ E F` on `R × (C × (L × K))` with its marginals. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms

section gen
variable {Ω X Y Z : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

lemma pd_psd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) : (pureDensity v).PosSemidef := by
  have : pureDensity v = Matrix.vecMulVec (v : ι → ℂ) (star (v : ι → ℂ)) := by
    ext i j; simp [pureDensity, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

omit [Fintype Ω] [DecidableEq Ω] in
/-- complementary marginals of a pure state along a splitting have equal entropy. -/
lemma pure_comp (Φ : Ω ≃ X × Y) (w : EuclideanSpace ℂ Ω) :
    vnEntropy (marg Φ (pureDensity w)) =
      vnEntropy (marg (Φ.trans (Equiv.prodComm X Y)) (pureDensity w)) := by
  let v : EuclideanSpace ℂ (X × Y) := WithLp.toLp 2 fun p => w (Φ.symm p)
  have e1 : marg Φ (pureDensity w) = trR (pureDensity v) := by
    ext i j; simp [marg, trR, pureDensity, v, reindex_apply]
  have e2 : marg (Φ.trans (Equiv.prodComm X Y)) (pureDensity w) = trF (pureDensity v) := by
    ext i j; simp [marg, trR, trF, pureDensity, v, reindex_apply]
  rw [e1, e2, vn_pure_marginals]

def rX : (X × Y) × Z ≃ X × (Y × Z) := Equiv.prodAssoc X Y Z

def rY : (X × Y) × Z ≃ Y × (X × Z) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- subadditivity along a splitting `Ω ≃ (X × Y) × Z`. -/
lemma subadd_split [Nonempty X] [Nonempty Y] (Φ : Ω ≃ (X × Y) × Z) (ρ : Matrix Ω Ω ℂ)
    (hρ : ρ.PosSemidef) (htr : trace ρ = 1) :
    vnEntropy (marg Φ ρ) ≤ vnEntropy (marg (Φ.trans rX) ρ) + vnEntropy (marg (Φ.trans rY) ρ) := by
  have h := subadd (marg Φ ρ) (marg_psd Φ hρ) (by rw [marg_trace, htr])
  have e1 : trR (marg Φ ρ) = marg (Φ.trans rX) ρ := by
    ext i j
    simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type]
    rfl
  have e2 : trF (marg Φ ρ) = marg (Φ.trans rY) ρ := by
    ext i j
    simp only [trF, marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type]
    rfl
  rw [e1, e2] at h
  exact h

lemma pd_trace {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    (pureDensity v).trace = 1 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [hv] at h
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply, Complex.mul_conj]
  have : ∑ i, ((Complex.normSq (v i) : ℝ) : ℂ) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [this, ← h]; simp

end gen

section kraus
variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

lemma kraus_rank1 {K : Type*} [Fintype K] (E : K → Matrix B A ℂ) (u v : A → ℂ) :
    krausApply E (vecMulVec u (star v)) = ∑ k, vecMulVec (E k *ᵥ u) (star (E k *ᵥ v)) := by
  unfold krausApply
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma kraus_sum {K ι : Type*} [Fintype K] (E : K → Matrix B A ℂ) (s : Finset ι)
    (X : ι → Matrix A A ℂ) : krausApply E (∑ i ∈ s, X i) = ∑ i ∈ s, krausApply E (X i) := by
  show ∑ j, E j * (∑ i ∈ s, X i) * (E j)ᴴ = ∑ i ∈ s, ∑ j, E j * X i * (E j)ᴴ
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

end kraus

end X6CH


/-! X6 channel library, part 2: the two-channel Stinespring vector and its marginals. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms

variable {R A B C K L : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

/-- `ψ(r, a) = Ψ a r`. -/
def vecOf (Ψ : Matrix A R ℂ) : EuclideanSpace ℂ (R × A) := WithLp.toLp 2 fun p => Ψ p.2 p.1

/-- the Stinespring vector of `F ∘ E` applied to `vecOf Ψ`, environments `L` (for `F`) and `K`. -/
def lam (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ) :
    EuclideanSpace ℂ (R × (C × (L × K))) :=
  WithLp.toLp 2 fun x => (F x.2.2.1 * E x.2.2.2 * Ψ) x.2.1 x.1

/-- complementary-channel output `(k, k') ↦ tr(E_k σ E_k'ᴴ)`. -/
def comp (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ) : Matrix K K ℂ :=
  of fun k k' => trace (E k * σ * (E k')ᴴ)

/-- Stinespring isometry of a Kraus family. -/
def stV (F : L → Matrix C B ℂ) : Matrix (C × L) B ℂ := of fun p b => F p.2 p.1 b

def sRC : R × (C × (L × K)) ≃ (R × C) × (L × K) where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun y := (y.1.1, (y.1.2, y.2))
  left_inv _ := rfl
  right_inv _ := rfl

def sC : R × (C × (L × K)) ≃ C × (R × (L × K)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def sL : R × (C × (L × K)) ≃ L × (R × (C × K)) where
  toFun x := (x.2.2.1, (x.1, (x.2.1, x.2.2.2)))
  invFun y := (y.2.1, (y.2.2.1, (y.1, y.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def sK : R × (C × (L × K)) ≃ K × (R × (C × L)) where
  toFun x := (x.2.2.2, (x.1, (x.2.1, x.2.2.1)))
  invFun y := (y.2.1, (y.2.2.1, (y.2.2.2, y.1)))
  left_inv _ := rfl
  right_inv _ := rfl

def sCL : R × (C × (L × K)) ≃ (C × L) × (R × K) where
  toFun x := ((x.2.1, x.2.2.1), (x.1, x.2.2.2))
  invFun y := (y.2.1, (y.1.1, (y.1.2, y.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma mulVec_col (M : Matrix C A ℂ) (Ψ : Matrix A R ℂ) (r : R) :
    (M *ᵥ fun a => Ψ a r) = fun c => (M * Ψ) c r := by
  ext c; simp [mulVec, dotProduct, mul_apply]

lemma gram (Ψ : Matrix A R ℂ) :
    Ψ * Ψᴴ = ∑ r, vecMulVec (fun a => Ψ a r) (star fun a => Ψ a r) := by
  ext a a'; simp [mul_apply, Matrix.sum_apply, vecMulVec_apply]

lemma conj_eq (z : ℂ) : star z = conj z := rfl

lemma trace_mul_conjT {P Q : Type*} [Fintype P] [Fintype Q] (X Y : Matrix P Q ℂ) :
    trace (X * Yᴴ) = ∑ p, ∑ q, X p q * conj (Y p q) := by
  simp [trace, mul_apply, conjTranspose_apply, conj_eq]

lemma mul_conjT_apply {P P' Q : Type*} [Fintype Q] (X : Matrix P Q ℂ) (Y : Matrix P' Q ℂ)
    (p : P) (p' : P') : (X * Yᴴ) p p' = ∑ q, X p q * conj (Y p' q) := by
  simp [mul_apply, conjTranspose_apply, conj_eq]

lemma sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

/-- the `C` marginal is the output `F(E(ΨΨᴴ))`. -/
lemma m_C (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ) :
    marg sC (pureDensity (lam Ψ E F)) = krausApply F (krausApply E (Ψ * Ψᴴ)) := by
  rw [gram, kraus_sum]
  simp only [kraus_rank1, kraus_sum, mulVec_mulVec, mulVec_col]
  ext c c'
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam, sC,
    Equiv.coe_fn_symm_mk, Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type, Pi.star_apply,
    conj_eq, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_comm

/-- the `L × K`-free (`R × C`) marginal is `id ⊗ F` after `id ⊗ E`. -/
lemma m_RC (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ) :
    marg sRC (pureDensity (lam Ψ E F)) =
      idTensorSuperop (krausApply F) (idTensorSuperop (krausApply E) (pureDensity (vecOf Ψ))) := by
  ext ⟨r, c⟩ ⟨r', c'⟩
  have h1 : (of fun i i' => (idTensorSuperop (krausApply E) (pureDensity (vecOf Ψ))) (r, i) (r', i'))
      = krausApply E (vecMulVec (fun a => Ψ a r) (star fun a => Ψ a r')) := by
    ext b b'
    simp only [idTensorSuperop, of_apply]
    congr 2
  simp only [idTensorSuperop, of_apply] at h1 ⊢
  rw [h1, kraus_rank1, kraus_sum]
  simp only [kraus_rank1, mulVec_mulVec, mulVec_col]
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam, sRC,
    Equiv.coe_fn_symm_mk, Matrix.sum_apply, vecMulVec_apply, Fintype.sum_prod_type, Pi.star_apply,
    conj_eq, Matrix.mul_assoc]
  exact Finset.sum_comm

/-- the `K` marginal is the complementary output of `E`. -/
lemma m_K (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ)
    (hF : ∑ l, (F l)ᴴ * F l = 1) :
    marg sK (pureDensity (lam Ψ E F)) = comp E (Ψ * Ψᴴ) := by
  ext k k'
  have key : trace (E k * (Ψ * Ψᴴ) * (E k')ᴴ) =
      ∑ l, trace ((F l * E k * Ψ) * (F l * E k' * Ψ)ᴴ) := by
    have : ∀ l, trace ((F l * E k * Ψ) * (F l * E k' * Ψ)ᴴ) =
        trace ((F l)ᴴ * F l * (E k * (Ψ * Ψᴴ) * (E k')ᴴ)) := by
      intro l
      rw [show F l * E k * Ψ * (F l * E k' * Ψ)ᴴ = (F l * (E k * (Ψ * Ψᴴ) * (E k')ᴴ)) * (F l)ᴴ by
        simp only [conjTranspose_mul, Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [this, ← trace_sum, ← Matrix.sum_mul, hF, Matrix.one_mul]
  rw [comp, of_apply, key]
  simp only [trace_mul_conjT]
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam, sK,
    Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  exact sum3 _

/-- the `L` marginal is the complementary output of `F` on `E(ΨΨᴴ)`. -/
lemma m_L (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ) :
    marg sL (pureDensity (lam Ψ E F)) = comp F (krausApply E (Ψ * Ψᴴ)) := by
  ext l l'
  have key : trace (F l * krausApply E (Ψ * Ψᴴ) * (F l')ᴴ) =
      ∑ k, trace ((F l * E k * Ψ) * (F l' * E k * Ψ)ᴴ) := by
    show trace (F l * (∑ j, E j * (Ψ * Ψᴴ) * (E j)ᴴ) * (F l')ᴴ) = _
    simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [comp, of_apply, key]
  simp only [trace_mul_conjT]
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam, sL,
    Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  exact sum3 _

/-- the `C × L` marginal is the Stinespring image of `E(ΨΨᴴ)`. -/
lemma m_CL (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ) :
    marg sCL (pureDensity (lam Ψ E F)) = stV F * krausApply E (Ψ * Ψᴴ) * (stV F)ᴴ := by
  have hG : ∀ k, stV F * E k * Ψ = of fun (p : C × L) r => (F p.2 * E k * Ψ) p.1 r := by
    intro k; ext p r; simp [stV, mul_apply, Finset.sum_mul, Matrix.mul_assoc]
  have e : stV F * krausApply E (Ψ * Ψᴴ) * (stV F)ᴴ =
      ∑ k, (stV F * E k * Ψ) * (stV F * E k * Ψ)ᴴ := by
    show stV F * (∑ j, E j * (Ψ * Ψᴴ) * (E j)ᴴ) * (stV F)ᴴ = _
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e]
  simp only [hG]
  ext p p'
  simp only [Matrix.sum_apply, mul_conjT_apply, of_apply]
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam, sCL,
    Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- the `R` marginal. -/
lemma m_R (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ)
    (hE : ∑ k, (E k)ᴴ * E k = 1) (hF : ∑ l, (F l)ᴴ * F l = 1) :
    marg (Equiv.refl _) (pureDensity (lam Ψ E F)) = (Ψᴴ * Ψ)ᵀ := by
  have e : Ψᴴ * Ψ = ∑ l, ∑ k, (F l * E k * Ψ)ᴴ * (F l * E k * Ψ) := by
    have : ∀ l k, (F l * E k * Ψ)ᴴ * (F l * E k * Ψ) = Ψᴴ * ((E k)ᴴ * ((F l)ᴴ * F l) * E k) * Ψ := by
      intro l k; simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, hF, Matrix.mul_one, hE]
  rw [e]
  ext r r'
  simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, pureDensity, lam,
    Equiv.refl_symm, Equiv.refl_apply, Fintype.sum_prod_type, Matrix.sum_apply, mul_apply,
    conjTranspose_apply, conj_eq, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end X6CH


/-! X6 channel library, part 3: isometric invariance, the entropy of `id ⊗ E` on a pure state
equals the entropy of the complementary output, and the four entropy inequalities of the
two-channel Stinespring state. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms

/-- isometric invariance of the entropy. -/
lemma vn_iso {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    vnEntropy (V * X * Vᴴ) = vnEntropy X := by
  open scoped MatrixOrder in
  have h0 : (0 : Matrix n n ℂ) ≤ X := Matrix.nonneg_iff_posSemidef.mpr hX
  open scoped MatrixOrder in
  have hs : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  open scoped MatrixOrder in
  have hX' : X = CFC.sqrt X * CFC.sqrt X := (CFC.sqrt_mul_sqrt_self X h0).symm
  set s := CFC.sqrt X
  have e1 : V * X * Vᴴ = (V * s) * (V * s)ᴴ := by
    rw [conjTranspose_mul, hs]; conv_lhs => rw [hX']
    simp only [Matrix.mul_assoc]
  have e2 : (V * s)ᴴ * (V * s) = X := by
    rw [conjTranspose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, ← hX']
  rw [e1, vn_mul_conj, e2]

lemma kraus_psd {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] (E : K → Matrix B A ℂ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (krausApply E X).PosSemidef :=
  Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same (E k)

lemma kraus_trace {A B K : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype K]
    (E : K → Matrix B A ℂ) (hE : ∑ k, (E k)ᴴ * E k = 1) (X : Matrix A A ℂ) :
    trace (krausApply E X) = trace X := by
  show trace (∑ k, E k * X * (E k)ᴴ) = _
  rw [trace_sum]
  have : ∀ k, trace (E k * X * (E k)ᴴ) = trace ((E k)ᴴ * E k * X) := by
    intro k; rw [trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this, ← trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul]

variable {R A B C K L : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

lemma stV_iso (F : L → Matrix C B ℂ) (hF : ∑ l, (F l)ᴴ * F l = 1) : (stV F)ᴴ * stV F = 1 := by
  rw [← hF]
  ext b b'
  simp only [stV, mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact Finset.sum_comm

lemma kraus_id (X : Matrix B B ℂ) : krausApply (fun _ : Unit => (1 : Matrix B B ℂ)) X = X := by
  simp [krausApply]

lemma idT_id (Y : Matrix (R × B) (R × B) ℂ) :
    idTensorSuperop (krausApply (fun _ : Unit => (1 : Matrix B B ℂ))) Y = Y := by
  ext p q; simp only [idTensorSuperop, kraus_id, of_apply]

/-- entropy of `id ⊗ E` on a pure state = entropy of the complementary output. -/
theorem sc [Nonempty R] [Nonempty B] [Nonempty K] (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) :
    vnEntropy (idTensorSuperop (krausApply E) (pureDensity (vecOf Ψ))) =
      vnEntropy (comp E (Ψ * Ψᴴ)) := by
  have h := m_RC Ψ E (fun _ : Unit => (1 : Matrix B B ℂ))
  rw [idT_id] at h
  rw [← h, pure_comp, ← m_K Ψ E (fun _ : Unit => (1 : Matrix B B ℂ)) (by simp)]
  refine vn_marg_eq sK _ ?_ ?_ (pd_psd _)
  all_goals intro ω ω'
  all_goals simp only [sK, sRC, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Prod.ext_iff]
  all_goals simp

section ineq
variable [Nonempty R] [Nonempty C] [Nonempty L] [Nonempty K]

def p1 : R × (C × (L × K)) ≃ (R × (L × K)) × C where
  toFun x := ((x.1, (x.2.2.1, x.2.2.2)), x.2.1)
  invFun y := (y.1.1, (y.2, (y.1.2.1, y.1.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def p2 : R × (C × (L × K)) ≃ (C × (K × L)) × R where
  toFun x := ((x.2.1, (x.2.2.2, x.2.2.1)), x.1)
  invFun y := (y.2, (y.1.1, (y.1.2.2, y.1.2.1)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma tr_one (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ)
    (hE : ∑ k, (E k)ᴴ * E k = 1) (hF : ∑ l, (F l)ᴴ * F l = 1) (hΨ : trace (Ψ * Ψᴴ) = 1) :
    trace (pureDensity (lam Ψ E F)) = 1 := by
  rw [← marg_trace (Equiv.refl _), m_R Ψ E F hE hF, trace_transpose, trace_mul_comm, hΨ]

/-- the four inequalities: with `σ = ΨΨᴴ`, `S(K)+S(C) ≤ S(CL)+S(RC)`, `S(R)+S(L) ≤ S(RC)+S(CL)`,
`S(CL) ≤ S(C)+S(L)`, `S(CL) ≤ S(R)+S(K)`. -/
theorem ineqs (Ψ : Matrix A R ℂ) (E : K → Matrix B A ℂ) (F : L → Matrix C B ℂ)
    (hE : ∑ k, (E k)ᴴ * E k = 1) (hF : ∑ l, (F l)ᴴ * F l = 1) (hΨ : trace (Ψ * Ψᴴ) = 1) :
    let SR := vnEntropy (Ψ * Ψᴴ)
    let SC := vnEntropy (krausApply F (krausApply E (Ψ * Ψᴴ)))
    let SRC := vnEntropy
      (idTensorSuperop (krausApply F) (idTensorSuperop (krausApply E) (pureDensity (vecOf Ψ))))
    let SK := vnEntropy (comp E (Ψ * Ψᴴ))
    let SL := vnEntropy (comp F (krausApply E (Ψ * Ψᴴ)))
    let SCL := vnEntropy (krausApply E (Ψ * Ψᴴ))
    SK + SC ≤ SCL + SRC ∧ SR + SL ≤ SRC + SCL ∧ SCL ≤ SC + SL ∧ SCL ≤ SR + SK := by
  intro SR SC SRC SK SL SCL
  have hP : (pureDensity (lam Ψ E F)).PosSemidef := pd_psd _
  have ht : trace (pureDensity (lam Ψ E F)) = 1 := tr_one Ψ E F hE hF hΨ
  have eR : vnEntropy (marg (Equiv.refl _) (pureDensity (lam Ψ E F))) = SR := by
    rw [m_R Ψ E F hE hF, vn_transpose (isHermitian_conjTranspose_mul_self Ψ), ← vn_mul_conj]
  have eC : vnEntropy (marg sC (pureDensity (lam Ψ E F))) = SC := by rw [m_C]
  have eRC : vnEntropy (marg sRC (pureDensity (lam Ψ E F))) = SRC := by rw [m_RC]
  have eK : vnEntropy (marg sK (pureDensity (lam Ψ E F))) = SK := by rw [m_K Ψ E F hF]
  have eL : vnEntropy (marg sL (pureDensity (lam Ψ E F))) = SL := by rw [m_L]
  have eCL : vnEntropy (marg sCL (pureDensity (lam Ψ E F))) = SCL := by
    rw [m_CL, vn_iso _ (stV_iso F hF) _ (kraus_psd E (posSemidef_self_mul_conjTranspose Ψ))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ssa_split p1 (pureDensity (lam Ψ E F)) hP ht
    rw [pure_comp (p1.trans r21), pure_comp (p1.trans r31), pure_comp p1] at h
    rw [vn_marg_eq sCL ((p1.trans r21).trans (Equiv.prodComm _ _)) ?_ ?_ hP,
      vn_marg_eq sRC ((p1.trans r31).trans (Equiv.prodComm _ _)) ?_ ?_ hP,
      vn_marg_eq sK (p1.trans r1) ?_ ?_ hP,
      vn_marg_eq sC (p1.trans (Equiv.prodComm _ _)) ?_ ?_ hP, eCL, eRC, eK, eC] at h
    · linarith
    all_goals intro ω ω'
    all_goals simp only [sK, sRC, sCL, sC, p1, r21, r31, r1, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.ext_iff]
    all_goals tauto
  · have h := ssa_split p2 (pureDensity (lam Ψ E F)) hP ht
    rw [pure_comp (p2.trans r31), pure_comp p2] at h
    rw [vn_marg_eq sCL (p2.trans r21) ?_ ?_ hP,
      vn_marg_eq sRC ((p2.trans r31).trans (Equiv.prodComm _ _)) ?_ ?_ hP,
      vn_marg_eq sL (p2.trans r1) ?_ ?_ hP,
      vn_marg_eq (Equiv.refl _) (p2.trans (Equiv.prodComm _ _)) ?_ ?_ hP, eCL, eRC, eL, eR] at h
    · linarith
    all_goals intro ω ω'
    all_goals simp only [sL, sRC, sCL, p2, r21, r31, r1, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.ext_iff, Equiv.refl_apply]
    all_goals tauto
  · have h := subadd_split sCL (pureDensity (lam Ψ E F)) hP ht
    rw [vn_marg_eq sC (sCL.trans rX) ?_ ?_ hP, vn_marg_eq sL (sCL.trans rY) ?_ ?_ hP,
      eCL, eC, eL] at h
    · exact h
    all_goals intro ω ω'
    all_goals simp only [sL, sC, sCL, rX, rY, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Prod.ext_iff]
    all_goals tauto
  · have h := subadd_split (sCL.trans (Equiv.prodComm _ _)) (pureDensity (lam Ψ E F)) hP ht
    rw [← pure_comp, vn_marg_eq (Equiv.refl _) ((sCL.trans (Equiv.prodComm _ _)).trans rX) ?_ ?_ hP,
      vn_marg_eq sK ((sCL.trans (Equiv.prodComm _ _)).trans rY) ?_ ?_ hP,
      eCL, eR, eK] at h
    · exact h
    all_goals intro ω ω'
    all_goals simp only [sK, sCL, rX, rY, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.ext_iff, Equiv.refl_apply]
    all_goals tauto

end ineq
end X6CH


/-! X6 channel library, part 4: bridge to `entropyExchange`/`inputMutualInfo`/`loss` and the
data-processing inequalities of Adami–Cerf. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P08 (canonicalPurification)
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

lemma sqrt_herm (ρ : Matrix A A ℂ) : (cfc Real.sqrt ρ)ᴴ = cfc Real.sqrt ρ := by
  have : IsSelfAdjoint (cfc Real.sqrt ρ) := cfc_predicate _ _
  exact this

lemma sqrt_sq {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ * (cfc Real.sqrt ρ)ᴴ = ρ := by
  open scoped MatrixOrder in
  have h0 : (0 : Matrix A A ℂ) ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  rw [sqrt_herm, ← cfc_mul Real.sqrt Real.sqrt ρ]
  conv_rhs => rw [← cfc_id ℝ ρ]
  open scoped MatrixOrder in
  exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg h0 hx)

/-- the entropy exchange through the canonical purification. -/
lemma ee_eq (N : Superop A B) {ρ : Matrix A A ℂ} (hρ : ρ.IsHermitian) :
    entropyExchange N ρ =
      vnEntropy (idTensorSuperop N (pureDensity (vecOf (cfc Real.sqrt ρ)))) := by
  unfold entropyExchange
  simp only []
  congr 3
  ext z
  simp only [canonicalPurification, vecOf, PiLp.toLp_apply]
  have h := map_cfc_mat (reind (Fintype.equivFin A)) Real.sqrt ρ hρ
  simp only [reind_apply] at h
  have e : (fun i j => ρ ((Fintype.equivFin A).symm i) ((Fintype.equivFin A).symm j)) =
      reindex (Fintype.equivFin A) (Fintype.equivFin A) ρ := rfl
  rw [e, ← h]
  simp

lemma kraus_of_channel [Nonempty A] {N : Superop A B} (hN : IsChannel N) :
    ∃ (m : ℕ) (E : Fin m → Matrix B A ℂ), 0 < m ∧ ∑ k, (E k)ᴴ * E k = 1 ∧ N = krausApply E := by
  obtain ⟨m, E, hE, hNE⟩ := hN
  refine ⟨m, E, ?_, hE, funext hNE⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    obtain ⟨a⟩ := ‹Nonempty A›
    have := congrFun (congrFun hE a) a
    simp at this
  · exact h

lemma idT_comp {R : Type*} (M : Superop B C) (N : Superop A B) (X : Matrix (R × A) (R × A) ℂ) :
    idTensorSuperop (M ∘ N) X = idTensorSuperop M (idTensorSuperop N X) := rfl

/-- all entropic quantities of the two-channel problem, in terms of the Stinespring state. -/
theorem dpi [Nonempty A] [Nonempty B] [Nonempty C]
    (N : Superop A B) (M : Superop B C) (hN : IsChannel N) (hM : IsChannel M)
    (ρ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) :
    inputMutualInfo (M ∘ N) ρ ≤ inputMutualInfo N ρ ∧
    inputMutualInfo N ρ ≤ 2 * vnEntropy ρ ∧
    inputMutualInfo (M ∘ N) ρ ≤ inputMutualInfo M (N ρ) ∧
    inputMutualInfo M (N ρ) ≤ 2 * vnEntropy (M (N ρ)) ∧
    0 ≤ vnEntropy ρ + entropyExchange N ρ - vnEntropy (N ρ) ∧
    vnEntropy ρ + entropyExchange N ρ - vnEntropy (N ρ) ≤
      vnEntropy ρ + entropyExchange (M ∘ N) ρ - vnEntropy (M (N ρ)) := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  obtain ⟨m', F, hm', hF, rfl⟩ := kraus_of_channel hM
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin m') := ⟨⟨0, hm'⟩⟩
  set s := cfc Real.sqrt ρ
  have hs : s * sᴴ = ρ := sqrt_sq hρ.1
  have hΨ : trace (s * sᴴ) = 1 := by rw [hs, hρ.2]
  have hNρ : (krausApply E ρ).PosSemidef := kraus_psd E hρ.1
  set t := cfc Real.sqrt (krausApply E ρ)
  have ht : t * tᴴ = krausApply E ρ := sqrt_sq hNρ
  obtain ⟨i1, i2, i3, i4⟩ := ineqs s E F hE hF hΨ
  simp only [hs] at i1 i2 i3 i4
  have eN : entropyExchange (krausApply E) ρ = vnEntropy (comp E ρ) := by
    rw [ee_eq _ hρ.1.isHermitian, sc, hs]
  have eM : entropyExchange (krausApply F) (krausApply E ρ) =
      vnEntropy (comp F (krausApply E ρ)) := by
    rw [ee_eq _ hNρ.isHermitian, sc, ht]
  have eMN : entropyExchange (krausApply F ∘ krausApply E) ρ =
      vnEntropy (idTensorSuperop (krausApply F)
        (idTensorSuperop (krausApply E) (pureDensity (vecOf s)))) := by
    rw [ee_eq _ hρ.1.isHermitian, idT_comp]
  unfold inputMutualInfo
  simp only [Function.comp_apply, eN, eM, eMN]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `I(R:A)` of the canonical purification of a density matrix is `2 S(τ)`. -/
lemma mi_pure {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {τ : Matrix A A ℂ} (hτ : IsDensityMatrix τ) :
    QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation
      (pureDensity (canonicalPurification τ)) = 2 * vnEntropy τ := by
  unfold QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation
  set u := cfc Real.sqrt τ
  have hu : u * uᴴ = τ := sqrt_sq hτ.1
  have hv : canonicalPurification τ = vecOf u := rfl
  have hL : traceLeft (pureDensity (vecOf u)) = u * uᴴ := by
    ext a a'
    simp [traceLeft, pureDensity, vecOf, mul_apply, conjTranspose_apply]
  have hRL : vnEntropy (traceRight (pureDensity (vecOf u))) =
      vnEntropy (traceLeft (pureDensity (vecOf u))) := vn_pure_marginals (vecOf u)
  let Mv : Matrix (A × A) Unit ℂ := of fun p _ => vecOf u p
  have h1 : pureDensity (vecOf u) = Mv * Mvᴴ := by
    ext p q; simp [pureDensity, Mv, mul_apply, conjTranspose_apply]
  have h2 : Mvᴴ * Mv = 1 := by
    ext i j
    have : (Mvᴴ * Mv) i j = trace (u * uᴴ) := by
      simp only [Mv, mul_apply, conjTranspose_apply, of_apply, trace, diag_apply, vecOf,
        PiLp.toLp_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      simp [mul_comm]
    rw [this, hu, hτ.2]; simp [one_apply]
  rw [hv, hRL, hL, hu, h1, vn_mul_conj, h2, vn_one]
  ring

end X6CH


/-! X6 channel library, part 5: the loss/information balance for a single Kraus channel, via the
Stinespring state `lam Ψ E 1`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P08 (canonicalPurification)
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)
open QAlgorithms.Papers.Independent.Gap48.P33

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K]

/-- the identity Kraus family. -/
def F0 : Unit → Matrix B B ℂ := fun _ => 1

lemma kraus_F0 (X : Matrix B B ℂ) : krausApply (F0 (B := B)) X = X := kraus_id X

lemma idT_F0 {R : Type*} [Fintype R] [DecidableEq R] (Y : Matrix (R × B) (R × B) ℂ) :
    idTensorSuperop (krausApply (F0 (B := B))) Y = Y := idT_id Y

lemma F0_kraus : ∑ l, (F0 (B := B) l)ᴴ * F0 l = 1 := by simp [F0]

lemma vn_pd_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι)
    (h : trace (pureDensity v) = 1) : vnEntropy (pureDensity v) = 0 := by
  let Mv : Matrix ι Unit ℂ := of fun p _ => v p
  have h1 : pureDensity v = Mv * Mvᴴ := by
    ext p q; simp [pureDensity, Mv, mul_apply, conjTranspose_apply]
  have h2 : Mvᴴ * Mv = 1 := by
    ext i j
    have : (Mvᴴ * Mv) i j = trace (pureDensity v) := by
      simp only [Mv, mul_apply, conjTranspose_apply, of_apply, trace, diag_apply, pureDensity]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mul_comm]
    rw [this, h]; simp [one_apply]
  rw [h1, vn_mul_conj, h2, vn_one]

lemma comp_F0 (σ : Matrix B B ℂ) (hσ : trace σ = 1) : vnEntropy (comp (F0 (B := B)) σ) = 0 := by
  have : comp (F0 (B := B)) σ = 1 := by
    ext i j; simp [comp, F0, hσ, one_apply]
  rw [this, vn_one]

def sKB : A × (B × (Unit × K)) ≃ (K × B) × (A × Unit) where
  toFun x := ((x.2.2.2, x.2.1), (x.1, x.2.2.1))
  invFun y := (y.2.1, (y.1.2, (y.2.2, y.1.1)))
  left_inv _ := rfl
  right_inv _ := rfl

def sRK : A × (B × (Unit × K)) ≃ (A × K) × (B × Unit) where
  toFun x := ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
  invFun y := (y.1.1, (y.2.1, (y.2.2, y.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem balance [Nonempty A] [Nonempty B] [Nonempty K]
    (E : K → Matrix B A ℂ) (hE : IsKrausFamily E)
    (rho : Matrix A A ℂ) (hrho : IsDensityMatrix rho) :
    let N := krausApply E
    let omega := pureDensity (dilationReference E (canonicalPurification rho))
    loss N rho = middleConditionalInformation omega ∧
    loss N rho = QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation
      (discardMiddle omega) ∧
    entropyExchange N rho = vnEntropy (traceLeft (traceLeft omega)) ∧
    0 ≤ loss N rho ∧ loss N rho ≤ 2 * min (vnEntropy rho) (entropyExchange N rho) ∧
    inputMutualInfo N rho + loss N rho = 2 * vnEntropy rho ∧
    0 ≤ inputMutualInfo N rho ∧ inputMutualInfo N rho ≤ 2 * vnEntropy rho := by
  intro N omega
  have hE' : ∑ k, (E k)ᴴ * E k = 1 := hE
  set s := cfc Real.sqrt rho
  have hs : s * sᴴ = rho := sqrt_sq hrho.1
  have hΨ : trace (s * sᴴ) = 1 := by rw [hs, hrho.2]
  have hNρ : (krausApply E rho).PosSemidef := kraus_psd E hrho.1
  have htN : trace (krausApply E rho) = 1 := by rw [kraus_trace E hE', hrho.2]
  set P := pureDensity (lam s E (F0 (B := B)))
  have hP : P.PosSemidef := pd_psd _
  have hPt : trace P = 1 := tr_one s E F0 hE' F0_kraus hΨ
  -- entries of omega
  have hω : ∀ x y : A × (B × K), omega x y =
      P (x.1, (x.2.1, ((), x.2.2))) (y.1, (y.2.1, ((), y.2.2))) := by
    intro x y
    simp [omega, P, pureDensity, dilationReference, lam, F0, canonicalPurification, s, mul_apply]
  -- entropies of the Stinespring state
  obtain ⟨i1, i2, i3, i4⟩ := ineqs s E (F0 (B := B)) hE' F0_kraus hΨ
  simp only [hs, kraus_F0, idT_F0, comp_F0 _ htN] at i1 i2 i3 i4
  rw [← ee_eq _ hrho.1.isHermitian] at i1 i2
  have eEE : entropyExchange N rho = vnEntropy (comp E rho) := by
    rw [ee_eq _ hrho.1.isHermitian, sc, hs]
  have eR : vnEntropy (marg (Equiv.refl _) P) = vnEntropy rho := by
    rw [m_R s E F0 hE' F0_kraus, vn_transpose (isHermitian_conjTranspose_mul_self s), ← vn_mul_conj,
      hs]
  have eC : vnEntropy (marg sC P) = vnEntropy (N rho) := by
    rw [m_C, kraus_F0, hs]
  have eRC : vnEntropy (marg sRC P) = entropyExchange N rho := by
    rw [m_RC, idT_F0, ee_eq _ hrho.1.isHermitian]
  have eK : vnEntropy (marg sK P) = entropyExchange N rho := by
    rw [m_K s E F0 F0_kraus, hs, eEE]
  have eCL : vnEntropy (marg sCL P) = vnEntropy (N rho) := by
    rw [m_CL, vn_iso _ (stV_iso F0 F0_kraus) _ (kraus_psd E (posSemidef_self_mul_conjTranspose s)), hs]
  have eKB : vnEntropy (marg sKB P) = vnEntropy rho := by
    rw [pure_comp, ← eR]
    refine vn_marg_eq (Equiv.refl _) _ ?_ ?_ hP
    all_goals intro ω ω'
    all_goals simp only [sKB, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Prod.ext_iff, Equiv.refl_apply]
    all_goals (try simp)
    all_goals (try tauto)
  have eRK : vnEntropy (marg sRK P) = vnEntropy (N rho) := by
    rw [pure_comp, ← eCL]
    refine vn_marg_eq sCL _ ?_ ?_ hP
    all_goals intro ω ω'
    all_goals simp only [sRK, sCL, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Prod.ext_iff]
    all_goals (try simp)
    all_goals (try tauto)
  have sub : vnEntropy (marg sRC P) ≤ vnEntropy (marg (Equiv.refl _) P) + vnEntropy (marg sC P) := by
    have h := subadd_split sRC P hP hPt
    rw [vn_marg_eq (Equiv.refl _) (sRC.trans rX) ?_ ?_ hP, vn_marg_eq sC (sRC.trans rY) ?_ ?_ hP] at h
    · exact h
    all_goals intro ω ω'
    all_goals simp only [sRC, sC, rX, rY, Equiv.coe_fn_mk, Equiv.trans_apply,
      Equiv.prodAssoc_apply, Prod.ext_iff, Equiv.refl_apply]
    all_goals tauto
  -- the matrices of the statement as marginals
  have hM0 : vnEntropy omega = 0 := vn_pd_zero _ (by
    show trace omega = 1
    rw [← hPt]
    simp only [trace, diag_apply, hω, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    try rfl)
  have hMCI : middleConditionalInformation omega = vnEntropy (marg sRC P) +
      vnEntropy (marg sKB P) - vnEntropy (marg sC P) := by
    show vnEntropy (fun i j : A × B => ∑ b : K, omega (i.1, (i.2, b)) (j.1, (j.2, b))) +
      vnEntropy (fun i j : K × B => ∑ a : A, omega (a, (i.2, i.1)) (a, (j.2, j.1))) -
      vnEntropy (traceLeft (fun x y : (A × K) × B => omega (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2)))) -
      vnEntropy (fun x y : (A × K) × B => omega (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) = _
    have e4 : vnEntropy (fun x y : (A × K) × B => omega (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) =
        vnEntropy omega := by
      have := vn_reind (show A × (B × K) ≃ (A × K) × B from
        { toFun := fun x => ((x.1, x.2.2), x.2.1), invFun := fun y => (y.1.1, (y.2, y.1.2)),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) omega (pd_psd _).1
      exact this
    have h1 : (fun i j : A × B => ∑ b : K, omega (i.1, (i.2, b)) (j.1, (j.2, b))) = marg sRC P := by
      ext i j
      simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, sRC, Equiv.coe_fn_symm_mk,
        Fintype.sum_prod_type, hω]
      simp
    have h2 : (fun i j : K × B => ∑ a : A, omega (a, (i.2, i.1)) (a, (j.2, j.1))) = marg sKB P := by
      ext i j
      simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, sKB, Equiv.coe_fn_symm_mk,
        Fintype.sum_prod_type, hω]
      simp
    have h3 : traceLeft (fun x y : (A × K) × B => omega (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) =
        marg sC P := by
      ext i j
      simp only [traceLeft, marg, trR, reindex_apply, submatrix_apply, of_apply, sC,
        Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, hω]
      simp
    rw [e4, hM0, h1, h2, h3]; ring
  have hD : discardMiddle omega = marg sRK P := by
    ext i j
    simp only [discardMiddle, marg, trR, reindex_apply, submatrix_apply, of_apply, sRK,
      Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, hω]
    simp
  have hDR : traceRight (marg sRK P) = marg (Equiv.refl _) P := by
    ext i j
    simp only [traceRight, marg, trR, reindex_apply, submatrix_apply, of_apply, sRK,
      Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Equiv.refl_symm, Equiv.refl_apply]
    try simp only [Finset.univ_unique, Finset.sum_singleton]
    try exact Finset.sum_comm
  have hDL : traceLeft (marg sRK P) = marg sK P := by
    ext i j
    simp only [traceLeft, marg, trR, reindex_apply, submatrix_apply, of_apply, sRK, sK,
      Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    try simp only [Finset.univ_unique, Finset.sum_singleton]
    try rfl
  have hLL : traceLeft (traceLeft omega) = marg sK P := by
    ext i j
    simp only [traceLeft, marg, trR, reindex_apply, submatrix_apply, of_apply, sK,
      Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, hω]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have hL : loss N rho = vnEntropy rho + entropyExchange N rho - vnEntropy (N rho) := rfl
  have hI : inputMutualInfo N rho = vnEntropy rho + vnEntropy (N rho) - entropyExchange N rho := rfl
  rw [eR, eC, eRC] at sub
  rw [← eEE] at i4
  have hmin : 2 * min (vnEntropy rho) (entropyExchange N rho) =
      min (2 * vnEntropy rho) (2 * entropyExchange N rho) :=
    mul_min_of_nonneg _ _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMCI, eRC, eKB, eC, hL]; ring
  · unfold QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation
    rw [hD, hDR, hDL, eR, eK, eRK, hL]
  · rw [hLL, eK]
  · rw [hL]; linarith
  · rw [hmin, hL]; exact le_min (by linarith) (by linarith)
  · rw [hL, hI]; ring
  · rw [hI]; linarith
  · rw [hI]; linarith

end X6CH


noncomputable section

open Polynomial

namespace X6G41D

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_sub (d : n → ℝ) : spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ))) ⊆ Set.range d := by
  intro μ hμ
  by_contra hc
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have e : (μ • 1 : Matrix n n ℂ) = Matrix.diagonal (fun _ => (μ : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.real_smul]
    · simp [Matrix.one_apply, h]
  rw [Algebra.algebraMap_eq_smul_one, e, Matrix.diagonal_sub,
    Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  simp only [isUnit_iff_ne_zero, ne_eq, sub_eq_zero]
  intro h
  apply hc
  refine ⟨i, ?_⟩
  have := congrArg Complex.re h
  simpa using this.symm

lemma aeval_diag (d : n → ℝ) (P : ℝ[X]) :
    aeval (Matrix.diagonal (fun i => (d i : ℂ))) P =
      Matrix.diagonal (fun i => ((P.eval (d i) : ℝ) : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, Matrix.diagonal_add]
  | monomial k a =>
    rw [aeval_monomial, Matrix.diagonal_pow, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      ← Matrix.diagonal_smul]
    congr 1; funext i
    simp only [eval_monomial, Pi.smul_apply, Pi.pow_apply, Complex.real_smul]
    push_cast; ring

lemma cfc_diag (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
  classical
  set S := Finset.univ.image d
  set P := Lagrange.interpolate S id f
  have hP : ∀ i, P.eval (d i) = f (d i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) (r := f)
      (Set.injOn_id _) (Finset.mem_image_of_mem d (Finset.mem_univ i))
    rwa [id] at this
  have hsa : IsSelfAdjoint (Matrix.diagonal (fun i => (d i : ℂ))) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp
  rw [cfc_congr (g := fun t => P.eval t), cfc_polynomial P _ hsa, aeval_diag]
  · congr 1; funext i; rw [hP]
  · intro t ht
    obtain ⟨i, rfl⟩ := spec_sub d ht
    exact (hP i).symm

end X6G41D


/-! X6 channel library, part 6: entropy of block-diagonal (classical-quantum) states, concavity of
the conditional entropy `S(XY) - S(Y)` and of the entropy, from strong subadditivity. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms Real

lemma vn_diag' {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    vnEntropy (Matrix.diagonal fun i => (f i : ℂ)) = ∑ i, negMulLog (f i) / log 2 := by
  unfold vnEntropy
  rw [X6G41D.cfc_diag, Matrix.trace_diagonal, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_re, Real.logb, negMulLog]
  ring

lemma vn_eig' {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    vnEntropy A = ∑ i, negMulLog (hA.eigenvalues i) / log 2 := by
  rw [vn_eig hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Real.logb, negMulLog]
  ring

lemma eig_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (htr : trace A = 1) : ∑ i, hA.eigenvalues i = 1 := by
  have h := hA.trace_eq_sum_eigenvalues
  rw [htr] at h
  have h2 : ((∑ i, hA.eigenvalues i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
  exact_mod_cast h2

section blocks
variable {Z J : Type*} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]

/-- entropy of a block-diagonal mixture `⊕_j w_j ω_j`, in bits. -/
theorem blk_ent (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ω : J → Matrix Z Z ℂ)
    (hω : ∀ j, (ω j).PosSemidef) (htr : ∀ j, trace (ω j) = 1) :
    vnEntropy (blockDiagonal fun j => (w j : ℂ) • ω j) =
      ∑ j, negMulLog (w j) / log 2 + ∑ j, w j * vnEntropy (ω j) := by
  let U : J → Matrix Z Z ℂ := fun j => ((hω j).1.eigenvectorUnitary : Matrix Z Z ℂ)
  let lam : J → Z → ℝ := fun j => (hω j).1.eigenvalues
  have hU : ∀ j, (U j)ᴴ * U j = 1 := fun j =>
    Unitary.star_mul_self_of_mem (hω j).1.eigenvectorUnitary.2
  have hdec : ∀ j, (w j : ℂ) • ω j =
      U j * diagonal (fun i => ((w j * lam j i : ℝ) : ℂ)) * (U j)ᴴ := by
    intro j
    have h := (hω j).1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    conv_lhs => rw [h]
    have : diagonal (fun i => ((w j * lam j i : ℝ) : ℂ)) =
        (w j : ℂ) • diagonal (RCLike.ofReal ∘ (hω j).1.eigenvalues) := by
      ext a b; by_cases hab : a = b <;> simp [diagonal_apply, hab, lam]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hB : (blockDiagonal fun j => (w j : ℂ) • ω j) =
      blockDiagonal U * diagonal (fun p : Z × J => ((w p.2 * lam p.2 p.1 : ℝ) : ℂ)) *
        (blockDiagonal U)ᴴ := by
    simp only [hdec]
    rw [blockDiagonal_mul, blockDiagonal_mul, blockDiagonal_conjTranspose, blockDiagonal_diagonal]
  have hW : (blockDiagonal U)ᴴ * blockDiagonal U = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hU]
    exact blockDiagonal_one
  have hD : (diagonal (fun p : Z × J => ((w p.2 * lam p.2 p.1 : ℝ) : ℂ))).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun p => ?_
    have := (hω p.2).eigenvalues_nonneg p.1
    exact_mod_cast mul_nonneg (hw p.2) this
  rw [hB, vn_iso _ hW _ hD, vn_diag']
  have key : ∀ j, ∑ i, negMulLog (w j * lam j i) / log 2 =
      negMulLog (w j) / log 2 + w j * vnEntropy (ω j) := by
    intro j
    simp only [negMulLog_mul, add_div, Finset.sum_add_distrib]
    rw [vn_eig' (hω j).1, Finset.mul_sum]
    congr 1
    · rw [← Finset.sum_div, ← Finset.sum_mul, eig_sum (hω j).1 (htr j), one_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lam]; ring
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [key, Finset.sum_add_distrib]

end blocks

section concave
variable {X Y J : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype J] [DecidableEq J]

lemma psd_smul {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) : ((c : ℂ) • M).PosSemidef := by
  have := hM.smul (show (0 : ℂ) ≤ (c : ℂ) from by exact_mod_cast hc)
  exact this

lemma blk_psd {Z : Type*} [Fintype Z] [DecidableEq Z] (M : J → Matrix Z Z ℂ)
    (hM : ∀ j, (M j).PosSemidef) : (blockDiagonal M).PosSemidef := by
  let P : J → Matrix Z (Z × J) ℂ := fun j => of fun z p => if p = (z, j) then 1 else 0
  have : blockDiagonal M = ∑ j, (P j)ᴴ * M j * P j := by
    ext p q
    simp only [blockDiagonal_apply, Matrix.sum_apply, mul_apply, conjTranspose_apply, P, of_apply]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.ext_iff]
    obtain ⟨z, j⟩ := p
    obtain ⟨z', j'⟩ := q
    simp only
    by_cases h : j = j'
    · subst h
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      by_cases h1 : j = b
      · subst h1; simp [h, Ne.symm h]
      · simp [h1]
  rw [this]
  exact Matrix.posSemidef_sum _ fun j _ => (hM j).conjTranspose_mul_mul_same (P j)

/-- concavity of the conditional entropy `S(XY) - S(Y)` (from SSA). -/
theorem cond_concave [Nonempty X] [Nonempty Y] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (ω : J → Matrix (X × Y) (X × Y) ℂ) (hω : ∀ j, IsDensityMatrix (ω j)) :
    ∑ j, w j * (vnEntropy (ω j) - vnEntropy (trF (ω j))) ≤
      vnEntropy (∑ j, (w j : ℂ) • ω j) - vnEntropy (trF (∑ j, (w j : ℂ) • ω j)) := by
  haveI : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  let e : (X × Y) × J ≃ X × (J × Y) :=
    { toFun := fun p => (p.1.1, (p.2, p.1.2)), invFun := fun q => ((q.1, q.2.2), q.2.1),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e' : Y × J ≃ J × Y := Equiv.prodComm Y J
  set Bl := blockDiagonal fun j => (w j : ℂ) • ω j
  set τ := reindex e e Bl
  have hBl : Bl.PosSemidef := blk_psd _ fun j => psd_smul (hω j).1 (hw j)
  have hτ : τ.PosSemidef := by simp only [τ, reindex_apply]; exact hBl.submatrix _
  have hτt : trace τ = 1 := by
    simp only [τ]
    rw [trace_reind, trace_blockDiagonal]
    simp only [trace_smul, (hω _).2, smul_eq_mul, mul_one]
    exact_mod_cast hw1
  have h := ssa τ hτ hτt
  have e1 : trB τ = ∑ j, (w j : ℂ) • ω j := by
    ext p q
    simp only [trB, τ, reindex_apply, submatrix_apply, of_apply, Bl, blockDiagonal_apply, e,
      Equiv.coe_fn_symm_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp
  have e2 : trF τ = reindex e' e' (blockDiagonal fun j => (w j : ℂ) • trF (ω j)) := by
    ext p q
    simp only [trF, τ, reindex_apply, submatrix_apply, of_apply, Bl, blockDiagonal_apply, e, e',
      Equiv.coe_fn_symm_mk, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum]
  have e3 : trF (trF τ) = trF (∑ j, (w j : ℂ) • ω j) := by
    rw [← e1, trF_trB]
  have hT : vnEntropy τ = ∑ j, negMulLog (w j) / log 2 + ∑ j, w j * vnEntropy (ω j) := by
    simp only [τ]
    rw [vn_reind _ _ hBl.1, blk_ent w hw ω (fun j => (hω j).1) fun j => (hω j).2]
  have hT2 : vnEntropy (trF τ) =
      ∑ j, negMulLog (w j) / log 2 + ∑ j, w j * vnEntropy (trF (ω j)) := by
    rw [e2, vn_reind _ _ (blk_psd _ fun j => psd_smul (trF_psd (hω j).1) (hw j)).1,
      blk_ent w hw _ (fun j => trF_psd (hω j).1) fun j => by rw [trace_trF, (hω j).2]]
  rw [e1, e3, hT, hT2] at h
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- concavity of the entropy. -/
theorem ent_concave {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (σ : J → Matrix Z Z ℂ)
    (hσ : ∀ j, IsDensityMatrix (σ j)) :
    ∑ j, w j * vnEntropy (σ j) ≤ vnEntropy (∑ j, (w j : ℂ) • σ j) := by
  let e : Z ≃ Z × Unit := addU1
  have h := cond_concave (X := Z) (Y := Unit) w hw hw1 (fun j => reindex e e (σ j)) fun j =>
    ⟨by rw [reindex_apply]; exact (hσ j).1.submatrix _, by rw [trace_reind, (hσ j).2]⟩
  have t1 : ∀ M : Matrix Z Z ℂ, trace M = 1 → trF (reindex e e M) = 1 := by
    intro M hM
    ext i j
    have : trF (reindex e e M) i j = trace M := by
      simp [trF, e, addU1, trace, reindex_apply]
    rw [this, hM]; simp
  have hsum : ∑ j, (w j : ℂ) • reindex e e (σ j) = reindex e e (∑ j, (w j : ℂ) • σ j) := by
    ext a b; simp [reindex_apply, Matrix.sum_apply]
  have htr : trace (∑ j, (w j : ℂ) • σ j) = 1 := by
    rw [trace_sum]; simp only [trace_smul, (hσ _).2, smul_eq_mul, mul_one]; exact_mod_cast hw1
  have hH : (∑ j, (w j : ℂ) • σ j).IsHermitian :=
    (Matrix.posSemidef_sum _ fun j _ => psd_smul (hσ j).1 (hw j)).1
  rw [hsum, t1 _ htr, vn_one, vn_reind _ _ hH] at h
  have r1 : ∀ j, vnEntropy (reindex e e (σ j)) = vnEntropy (σ j) := fun j => vn_reind _ _ (hσ j).1.1
  have r2 : ∀ j, vnEntropy (trF (reindex e e (σ j))) = 0 := fun j => by rw [t1 _ (hσ j).2, vn_one]
  simp only [r1, r2, sub_zero] at h
  exact h

end concave
end X6CH


/-! X6 channel library, part 7: convexity of the input mutual information under mixing of
channels and concavity in the input. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P08 (canonicalPurification)
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)
open QAlgorithms.Papers.Independent.Information100.P27 (average)
open QAlgorithms.Papers.Independent.Gap48.P33

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J]

lemma trF_sum {P Q : Type*} [Fintype P] [Fintype Q] (c : J → ℂ) (ω : J → Matrix (P × Q) (P × Q) ℂ) :
    trF (∑ j, c j • ω j) = ∑ j, c j • trF (ω j) := by
  ext a b
  simp only [trF, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma kraus_lin {K : Type*} [Fintype K] (E : K → Matrix B A ℂ) (c : J → ℂ)
    (σ : J → Matrix A A ℂ) : krausApply E (∑ j, c j • σ j) = ∑ j, c j • krausApply E (σ j) := by
  rw [kraus_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ∑ k, E k * (c j • σ j) * (E k)ᴴ = c j • ∑ k, E k * σ j * (E k)ᴴ
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- the output-reference state of a Kraus channel: its `B` marginal and density. -/
lemma out_facts [Nonempty A] [Nonempty B] {m : ℕ} [NeZero m] (E : Fin m → Matrix B A ℂ)
    (hE : ∑ k, (E k)ᴴ * E k = 1) (s : Matrix A A ℂ) (hs : trace (s * sᴴ) = 1) :
    trF (idTensorSuperop (krausApply E) (pureDensity (vecOf s))) = krausApply E (s * sᴴ) ∧
    IsDensityMatrix (idTensorSuperop (krausApply E) (pureDensity (vecOf s))) := by
  have h := m_RC s E (F0 (B := B))
  rw [idT_F0] at h
  have hP : (pureDensity (lam s E (F0 (B := B)))).PosSemidef := pd_psd _
  have hPt := tr_one s E F0 hE F0_kraus hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← h, ← kraus_F0 (krausApply E (s * sᴴ)), ← m_C]
    ext i j
    simp only [trF, marg, trR, reindex_apply, submatrix_apply, of_apply, sRC, sC,
      Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  · rw [← h]; exact marg_psd _ hP
  · rw [← h, marg_trace, hPt]

lemma idT_mixed {R : Type*} (w : J → ℝ) (N : J → Superop A B) (X : Matrix (R × A) (R × A) ℂ) :
    idTensorSuperop (mixedChannel w N) X = ∑ j, (w j : ℂ) • idTensorSuperop (N j) X := by
  ext p q
  simp [idTensorSuperop, mixedChannel, average, Matrix.sum_apply]

theorem mixing [Nonempty A] [Nonempty B]
    (rho : Matrix A A ℂ) (hrho : IsDensityMatrix rho)
    (w : J → ℝ) (hw : ProbabilityWeights w)
    (N : J → Superop A B) (hN : ∀ j, IsChannel (N j)) :
    inputMutualInfo (mixedChannel w N) rho ≤ ∑ j, w j * inputMutualInfo (N j) rho := by
  choose m E hm hE hNE using fun j => kraus_of_channel (hN j)
  set s := cfc Real.sqrt rho
  have hs : s * sᴴ = rho := sqrt_sq hrho.1
  have hΨ : trace (s * sᴴ) = 1 := by rw [hs, hrho.2]
  let ω : J → Matrix (A × B) (A × B) ℂ := fun j => idTensorSuperop (N j) (pureDensity (vecOf s))
  have hfacts : ∀ j, trF (ω j) = N j rho ∧ IsDensityMatrix (ω j) := by
    intro j
    haveI : NeZero (m j) := ⟨(hm j).ne'⟩
    have := out_facts (E j) (hE j) s hΨ
    simp only [ω, hNE j]
    rw [← hs]
    exact this
  have hEE : ∀ j, entropyExchange (N j) rho = vnEntropy (ω j) := fun j =>
    ee_eq _ hrho.1.isHermitian
  have hEEm : entropyExchange (mixedChannel w N) rho = vnEntropy (∑ j, (w j : ℂ) • ω j) := by
    rw [ee_eq _ hrho.1.isHermitian, idT_mixed]
  have hmix : mixedChannel w N rho = trF (∑ j, (w j : ℂ) • ω j) := by
    rw [trF_sum]
    simp only [mixedChannel, average, fun j => (hfacts j).1]
  have hc := cond_concave w hw.1 hw.2 ω fun j => (hfacts j).2
  unfold inputMutualInfo
  rw [hEEm, hmix]
  simp only [hEE, ← fun j => (hfacts j).1]
  have e : ∑ j, w j * (vnEntropy rho + vnEntropy (trF (ω j)) - vnEntropy (ω j)) =
      vnEntropy rho - ∑ j, w j * (vnEntropy (ω j) - vnEntropy (trF (ω j))) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hw.2, one_mul]
    ring
  rw [e]
  linarith

lemma stV_conj_apply {K : Type*} [Fintype K] (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ)
    (p q : B × K) :
    (stV E * σ * (stV E)ᴴ) p q = (E p.2 * σ * (E q.2)ᴴ) p.1 q.1 := by
  simp [stV, mul_apply, conjTranspose_apply]

lemma trF_stV {K : Type*} [Fintype K] [DecidableEq K] (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ) :
    trF (stV E * σ * (stV E)ᴴ) = comp E σ := by
  ext k k'
  simp only [trF, of_apply, stV_conj_apply, comp, trace, diag_apply]

theorem concavity [Nonempty A] [Nonempty B]
    (N : Superop A B) (hN : IsChannel N) (w : J → ℝ) (hw : ProbabilityWeights w)
    (rho : J → Matrix A A ℂ) (hrho : ∀ j, IsDensityMatrix (rho j)) :
    (∑ j, w j * inputMutualInfo N (rho j)) ≤ inputMutualInfo N (average w rho) := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set V := stV E
  have hV : Vᴴ * V = 1 := stV_iso E hE
  -- input mutual information of a density in terms of the Stinespring image
  have key : ∀ σ : Matrix A A ℂ, IsDensityMatrix σ →
      inputMutualInfo (krausApply E) σ =
        vnEntropy (krausApply E σ) + (vnEntropy (V * σ * Vᴴ) - vnEntropy (trF (V * σ * Vᴴ))) := by
    intro σ hσ
    unfold inputMutualInfo
    rw [ee_eq _ hσ.1.isHermitian, sc, sqrt_sq hσ.1, vn_iso _ hV _ hσ.1, trF_stV]
    ring
  have dens : ∀ σ : Matrix A A ℂ, IsDensityMatrix σ → IsDensityMatrix (V * σ * Vᴴ) := by
    intro σ hσ
    refine ⟨hσ.1.mul_mul_conjTranspose_same V, ?_⟩
    rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, hσ.2]
  have densN : ∀ σ : Matrix A A ℂ, IsDensityMatrix σ → IsDensityMatrix (krausApply E σ) :=
    fun σ hσ => ⟨kraus_psd E hσ.1, by rw [kraus_trace E hE, hσ.2]⟩
  have hav : IsDensityMatrix (average w rho) := by
    refine ⟨Matrix.posSemidef_sum _ fun j _ => psd_smul (hrho j).1 (hw.1 j), ?_⟩
    simp only [average, trace_sum, trace_smul, (hrho _).2, smul_eq_mul, mul_one]
    exact_mod_cast hw.2
  have hlinV : V * average w rho * Vᴴ = ∑ j, (w j : ℂ) • (V * rho j * Vᴴ) := by
    simp only [average, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hlinN : krausApply E (average w rho) = ∑ j, (w j : ℂ) • krausApply E (rho j) :=
    kraus_lin E _ _
  have h1 := cond_concave w hw.1 hw.2 (fun j => V * rho j * Vᴴ) fun j => dens _ (hrho j)
  have h2 := ent_concave w hw.1 hw.2 (fun j => krausApply E (rho j)) fun j => densN _ (hrho j)
  rw [key _ hav, hlinV, hlinN]
  simp only [fun j => key _ (hrho j), mul_add, Finset.sum_add_distrib]
  linarith

end X6CH


/-! X6 channel library, part 8: classical-quantum states and the measured-input Holevo balance. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms Real
open QAlgorithms.Papers.Independent.Information100.P27 (shannon average labelInformation)
open QAlgorithms.Papers.Independent.Dependency50.P24 (cqState)
open QAlgorithms.Papers.Independent.Gap48.P33

variable {A B K J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

lemma vn_any {ι : Type*} [Fintype ι] (d d' : DecidableEq ι) (M : Matrix ι ι ℂ) :
    @vnEntropy ι _ d M = @vnEntropy ι _ d' M := by
  cases Subsingleton.elim d d'; rfl

lemma shannon_eq (w : J → ℝ) : shannon w = ∑ j, negMulLog (w j) / log 2 := by
  unfold shannon
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Real.logb, negMulLog]; ring

lemma cq_eq {H : Type} [Fintype H] [DecidableEq H] (w : J → ℝ) (ρ : J → Matrix H H ℂ) :
    cqState w ρ = reindex (Equiv.prodComm H J) (Equiv.prodComm H J)
      (blockDiagonal fun j => (w j : ℂ) • ρ j) := by
  ext p q
  simp [cqState, blockDiagonal_apply, reindex_apply, eq_comm]

lemma cq_ent {H : Type} [Fintype H] [DecidableEq H] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ρ : J → Matrix H H ℂ) (hρ : ∀ j, IsDensityMatrix (ρ j)) :
    vnEntropy (cqState w ρ) = shannon w + ∑ j, w j * vnEntropy (ρ j) := by
  rw [cq_eq, vn_reind _ _ (blk_psd _ fun j => psd_smul (hρ j).1 (hw j)).1,
    blk_ent w hw ρ (fun j => (hρ j).1) fun j => (hρ j).2, shannon_eq]

lemma diag_ent (w : J → ℝ) : vnEntropy (diagonal fun j => (w j : ℂ)) = shannon w := by
  rw [vn_diag', shannon_eq]

lemma sqrt_mul_self' {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- an orthonormal mixture has the Shannon entropy of its weights. -/
lemma ortho_ent (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ψ : J → EuclideanSpace ℂ A)
    (hψ : Orthonormal ℂ ψ) : vnEntropy (average w fun j => pureDensity (ψ j)) = shannon w := by
  let M : Matrix A J ℂ := of fun a j => (Real.sqrt (w j) : ℂ) * ψ j a
  have h1 : average w (fun j => pureDensity (ψ j)) = M * Mᴴ := by
    ext a b
    simp only [average, Matrix.sum_apply, Matrix.smul_apply, pureDensity, of_apply, smul_eq_mul,
      mul_apply, conjTranspose_apply, M, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := sqrt_mul_self' (hw j)
    linear_combination (ψ j a * (starRingEnd ℂ) (ψ j b)) * this.symm
  have h2 : Mᴴ * M = diagonal fun j => (w j : ℂ) := by
    ext i j
    have hin := orthonormal_iff_ite.mp hψ i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
    simp only [mul_apply, conjTranspose_apply, M, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, diagonal_apply]
    have : ∑ a, (Real.sqrt (w i) : ℂ) * (starRingEnd ℂ) (ψ i a) * ((Real.sqrt (w j) : ℂ) * ψ j a) =
        (Real.sqrt (w i) : ℂ) * (Real.sqrt (w j) : ℂ) * dotProduct (star (ψ i : A → ℂ)) (ψ j : A → ℂ) := by
      simp only [dotProduct, Finset.mul_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [this]
    have hin' : dotProduct (star (ψ i : A → ℂ)) (ψ j : A → ℂ) = if i = j then 1 else 0 := by
      rw [dotProduct_comm]; exact hin
    rw [hin']
    by_cases hij : i = j
    · subst hij; simp [sqrt_mul_self' (hw i)]
    · simp [hij]
  rw [h1, vn_mul_conj, h2, diag_ent]

lemma dil_pd (E : K → Matrix B A ℂ) (ψ : EuclideanSpace ℂ A) :
    pureDensity (dilationVector E ψ) = stV E * pureDensity ψ * (stV E)ᴴ := by
  ext p q
  simp only [pureDensity, dilationVector, stV, of_apply, mul_apply, conjTranspose_apply,
    PiLp.toLp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

lemma dil_out (E : K → Matrix B A ℂ) (ψ : EuclideanSpace ℂ A) :
    trR (pureDensity (dilationVector E ψ)) = krausApply E (pureDensity ψ) := by
  have : pureDensity ψ = vecMulVec (ψ : A → ℂ) (star (ψ : A → ℂ)) := by
    ext a b; simp [pureDensity, vecMulVec_apply]
  rw [this, kraus_rank1]
  ext b b'
  simp [trR, pureDensity, dilationVector, Matrix.sum_apply, vecMulVec_apply, mulVec, dotProduct]

theorem measured [Nonempty A] [Nonempty B] [Nonempty K]
    (E : K → Matrix B A ℂ) (hE : IsKrausFamily E)
    (w : J → ℝ) (hw : ProbabilityWeights w)
    (psi : J → EuclideanSpace ℂ A) (hpsi : Orthonormal ℂ psi) :
    let output := fun j => krausApply E (pureDensity (psi j))
    let joint := cqState w (fun j => pureDensity (dilationVector E (psi j)))
    QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation (cqState w output) =
      labelInformation w output ∧
    vnEntropy (average w (fun j => pureDensity (psi j))) = shannon w ∧
    shannon w = labelInformation w output + middleConditionalInformation joint ∧
    classicalLoss w output = middleConditionalInformation joint := by
  intro output joint
  have hE' : ∑ k, (E k)ᴴ * E k = 1 := hE
  have hV := stV_iso E hE'
  have hpd : ∀ j, IsDensityMatrix (pureDensity (psi j)) := fun j =>
    ⟨pd_psd _, pd_trace _ (hpsi.1 j)⟩
  have hout : ∀ j, IsDensityMatrix (output j) := fun j =>
    ⟨kraus_psd E (hpd j).1, by simp only [output]; rw [kraus_trace E hE', (hpd j).2]⟩
  have hdil : ∀ j, IsDensityMatrix (pureDensity (dilationVector E (psi j))) := fun j => by
    rw [dil_pd]
    exact ⟨(hpd j).1.mul_mul_conjTranspose_same _, by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, (hpd j).2]⟩
  have hS0 : ∀ j, vnEntropy (pureDensity (dilationVector E (psi j))) = 0 := fun j =>
    vn_pd_zero _ (hdil j).2
  have hcq := cq_ent w hw.1 output hout
  have hjoint : vnEntropy joint = shannon w := by
    simp only [joint]; rw [cq_ent w hw.1 _ hdil]; simp [hS0]
  have hortho := ortho_ent w hw.1 psi hpsi
  have havg_out : average w output = traceLeft (cqState w output) := by
    ext b b'
    simp [average, traceLeft, cqState, Matrix.sum_apply]
  have hJ : traceRight (cqState w output) = diagonal fun j => (w j : ℂ) := by
    ext i j
    simp only [traceRight, cqState, of_apply, diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [if_true]
      rw [← Finset.mul_sum]
      have : ∑ x, output i x x = trace (output i) := rfl
      rw [this, (hout i).2, mul_one]
    · simp [h]
  -- the four marginals of the reordered joint state
  have hMCI : middleConditionalInformation joint =
      (shannon w + ∑ j, w j * vnEntropy (output j)) + shannon w -
        vnEntropy (average w output) - shannon w := by
    show vnEntropy (fun i j : J × B => ∑ k : K, joint (i.1, (i.2, k)) (j.1, (j.2, k))) +
      vnEntropy (fun i j : K × B => ∑ a : J, joint (a, (i.2, i.1)) (a, (j.2, j.1))) -
      vnEntropy (traceLeft (fun x y : (J × K) × B => joint (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2)))) -
      vnEntropy (fun x y : (J × K) × B => joint (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) = _
    have e1 : (fun i j : J × B => ∑ k : K, joint (i.1, (i.2, k)) (j.1, (j.2, k))) = cqState w output := by
      ext p q
      simp only [joint, output, cqState, ← dil_out]
      split_ifs with h
      · simp [trR, Finset.mul_sum]
      · simp
    have e2 : (fun i j : K × B => ∑ a : J, joint (a, (i.2, i.1)) (a, (j.2, j.1))) =
        reindex (Equiv.prodComm B K) (Equiv.prodComm B K)
          (stV E * average w (fun j => pureDensity (psi j)) * (stV E)ᴴ) := by
      ext p q
      simp only [joint, cqState, if_true, reindex_apply, submatrix_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, average, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dil_pd]
      rfl
    have e3 : traceLeft (fun x y : (J × K) × B => joint (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) =
        average w output := by
      rw [havg_out]
      ext b b'
      simp only [traceLeft, joint, output, cqState, of_apply, Fintype.sum_prod_type, ← dil_out]
      simp [trR, Finset.mul_sum]
    have e4 : vnEntropy (fun x y : (J × K) × B => joint (x.1.1, (x.2, x.1.2)) (y.1.1, (y.2, y.1.2))) =
        vnEntropy joint := by
      have := vn_reind (show J × (B × K) ≃ (J × K) × B from
        { toFun := fun x => ((x.1, x.2.2), x.2.1), invFun := fun y => (y.1.1, (y.2, y.1.2)),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) joint
        (by simp only [joint]; rw [cq_eq]; rw [reindex_apply]
            exact ((blk_psd _ fun j => psd_smul (hdil j).1 (hw.1 j)).submatrix _).1)
      exact this
    have hav : (average w fun j => pureDensity (psi j)).PosSemidef :=
      Matrix.posSemidef_sum _ fun j _ => psd_smul (hpd j).1 (hw.1 j)
    rw [e1, e2, e3, e4, hjoint, hcq, vn_reind _ _ (hav.mul_mul_conjTranspose_same _).1,
      vn_iso _ hV _ hav, hortho]
  refine ⟨?_, hortho, ?_, ?_⟩
  · unfold QAlgorithms.Papers.Independent.Dependency50.P19.mutualInformation labelInformation
    rw [vn_any (Classical.decEq B) inferInstance (average w output)]
    have hsum : ∀ j, @vnEntropy B _ (Classical.decEq B) (output j) = vnEntropy (output j) :=
      fun j => vn_any (Classical.decEq B) inferInstance (output j)
    simp only [hsum]
    rw [hJ, diag_ent, ← havg_out, hcq]; ring
  · rw [hMCI]; unfold labelInformation
    rw [vn_any (Classical.decEq B) inferInstance (average w output)]
    have hsum : ∀ j, @vnEntropy B _ (Classical.decEq B) (output j) = vnEntropy (output j) :=
      fun j => vn_any (Classical.decEq B) inferInstance (output j)
    simp only [hsum]
    ring
  · rw [hMCI]; unfold classicalLoss; rw [hcq]; ring

end X6CH


/-! X6 channel library, part 9: covariance invariance of the input mutual information and the
Pauli twirl bound for qubit channels. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6CH
open Matrix X6SSA QAlgorithms Real
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)
open QAlgorithms.Papers.Independent.Information100.P27 (average)
open QAlgorithms.Papers.Independent.Gap48.P33

variable {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]

lemma comp_psd (E : K → Matrix A A ℂ) {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    (comp E σ).PosSemidef := by
  rw [← trF_stV]; exact trF_psd (hσ.mul_mul_conjTranspose_same _)

/-- input mutual information is invariant under a covariance unitary. -/
theorem cov_inv [Nonempty A] [Nonempty K] (E : K → Matrix A A ℂ) (U : Matrix A A ℂ)
    (hU1 : Uᴴ * U = 1) (s : K → ℂ) (hs : ∀ k, s k * star (s k) = 1)
    (hc : ∀ k, E k * U = s k • (U * E k)) (σ : Matrix A A ℂ) (hσ : IsDensityMatrix σ) :
    inputMutualInfo (krausApply E) (U * σ * Uᴴ) = inputMutualInfo (krausApply E) σ := by
  have hd : IsDensityMatrix (U * σ * Uᴴ) := ⟨hσ.1.mul_mul_conjTranspose_same U, by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul, hσ.2]⟩
  have hterm : ∀ k k', E k * (U * σ * Uᴴ) * (E k')ᴴ = (s k * star (s k')) • (U * (E k * σ * (E k')ᴴ) * Uᴴ) := by
    intro k k'
    have h1 : E k * (U * σ * Uᴴ) * (E k')ᴴ = (E k * U) * σ * (E k' * U)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hc k, hc k']
    simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    rw [mul_comm (star (s k')) (s k)]
  have hN : krausApply E (U * σ * Uᴴ) = U * krausApply E σ * Uᴴ := by
    show ∑ k, E k * (U * σ * Uᴴ) * (E k)ᴴ = U * (∑ k, E k * σ * (E k)ᴴ) * Uᴴ
    simp only [hterm, hs, one_smul, Matrix.mul_sum, Matrix.sum_mul]
  have hC : comp E (U * σ * Uᴴ) = diagonal s * comp E σ * (diagonal s)ᴴ := by
    ext k k'
    simp only [comp, of_apply, hterm, trace_smul, smul_eq_mul, diagonal_conjTranspose, mul_diagonal,
      diagonal_mul]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    simp [Pi.star_apply]; ring
  have hD : (diagonal s)ᴴ * diagonal s = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp only [diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, one_apply_eq]
      rw [mul_comm]; exact hs i
    · simp [h, one_apply]
  unfold inputMutualInfo
  rw [ee_eq _ hd.1.isHermitian, sc, sqrt_sq hd.1, ee_eq _ hσ.1.isHermitian, sc, sqrt_sq hσ.1,
    vn_iso U hU1 σ hσ.1, hN, vn_iso U hU1 _ (kraus_psd E hσ.1), hC,
    vn_iso _ hD _ (comp_psd E hσ.1)]

/-- the four Paulis. -/
def pauli : Fin 4 → Matrix Bool Bool ℂ := ![1, pauliX, pauliY, pauliZ]

lemma pauli_unitary (j : Fin 4) : (pauli j)ᴴ * pauli j = 1 := by
  fin_cases j <;> ext a b <;> cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, mul_apply, Fintype.sum_bool, conjTranspose_apply]

lemma pauli_herm (j : Fin 4) : (pauli j)ᴴ = pauli j := by
  fin_cases j <;> ext a b <;> cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, conjTranspose_apply]

lemma twirl_avg (ρ : Matrix Bool Bool ℂ) (hρ : trace ρ = 1) :
    average (fun _ : Fin 4 => (1 / 4 : ℝ)) (fun j => pauli j * ρ * (pauli j)ᴴ) =
      diagonalSource (1 / 2) := by
  have ht : ρ false false + ρ true true = 1 := by
    rw [← hρ]; simp [trace, Fintype.sum_bool]; ring
  ext a b
  cases a <;> cases b <;>
    simp [average, pauli, pauliX, pauliY, pauliZ, mul_apply, Fintype.sum_bool, conjTranspose_apply,
      Fin.sum_univ_four, diagonalSource, Matrix.sum_apply, Complex.I_sq]
  all_goals ring_nf
  all_goals (try simp only [Complex.I_sq])
  all_goals first | ring1 | linear_combination (1/2 : ℂ) * ht | linear_combination (-1/2 : ℂ) * ht

/-- for a Pauli-covariant qubit Kraus channel, the maximally mixed input maximises `I`. -/
theorem twirl_max {m : ℕ} (E : Fin m → Matrix Bool Bool ℂ) (hm : 0 < m)
    (hE : ∑ k, (E k)ᴴ * E k = 1)
    (hcov : ∀ j : Fin 4, ∃ s : Fin m → ℂ, (∀ k, s k * star (s k) = 1) ∧
      ∀ k, E k * pauli j = s k • (pauli j * E k))
    (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ) :
    inputMutualInfo (krausApply E) ρ ≤ inputMutualInfo (krausApply E) (diagonalSource (1 / 2)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hch : IsChannel (krausApply E) := ⟨m, E, hE, fun _ => rfl⟩
  have hw : ProbabilityWeights (fun _ : Fin 4 => (1 / 4 : ℝ)) := ⟨fun _ => by norm_num, by
    simp [Fin.sum_univ_four]⟩
  have hdens : ∀ j, IsDensityMatrix (pauli j * ρ * (pauli j)ᴴ) := fun j =>
    ⟨hρ.1.mul_mul_conjTranspose_same _, by
      rw [trace_mul_comm, ← Matrix.mul_assoc, pauli_unitary, Matrix.one_mul, hρ.2]⟩
  have h := concavity (krausApply E) hch _ hw (fun j => pauli j * ρ * (pauli j)ᴴ) hdens
  rw [twirl_avg ρ hρ.2] at h
  have hinv : ∀ j, inputMutualInfo (krausApply E) (pauli j * ρ * (pauli j)ᴴ) =
      inputMutualInfo (krausApply E) ρ := by
    intro j
    obtain ⟨s, hs, hc⟩ := hcov j
    exact cov_inv E (pauli j) (pauli_unitary j) s hs hc ρ hρ
  simp only [hinv, Fin.sum_univ_four] at h
  linarith

end X6CH


/-! X6: concavity of `S(ρ) - S_e(N, ρ)` and the entropy exchange of a pure ensemble average. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6EX
open Matrix X6SSA X6CH QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)

lemma trF_stV' {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ) :
    trF (stV E * σ * (stV E)ᴴ) = X6CH.comp E σ := by
  ext k k'
  simp [trF, stV, mul_apply, conjTranspose_apply, X6CH.comp, trace]

/-- `S(σ) - S_e(N, σ)` as a conditional entropy of the Stinespring image. -/
lemma cond_form {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] {m : ℕ} [NeZero m] (E : Fin m → Matrix B A ℂ)
    (hE : ∑ k, (E k)ᴴ * E k = 1) {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    vnEntropy σ - entropyExchange (krausApply E) σ =
      vnEntropy (stV E * σ * (stV E)ᴴ) - vnEntropy (trF (stV E * σ * (stV E)ᴴ)) := by
  rw [ee_eq _ hσ.isHermitian, sc, sqrt_sq hσ, vn_iso _ (stV_iso E hE) _ hσ, trF_stV']

theorem concave2 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (N : Superop A B) (hN : IsChannel N) (rho0 rho1 : Matrix A A ℂ)
    (h0 : IsDensityMatrix rho0) (h1 : IsDensityMatrix rho1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    vnEntropy ((p : ℂ) • rho0 + ((1 - p : ℝ) : ℂ) • rho1) -
      entropyExchange N ((p : ℂ) • rho0 + ((1 - p : ℝ) : ℂ) • rho1) ≥
      p * (vnEntropy rho0 - entropyExchange N rho0) +
        (1 - p) * (vnEntropy rho1 - entropyExchange N rho1) := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set V := stV E
  have hV := stV_iso E hE
  set w : Fin 2 → ℝ := ![p, 1 - p]
  set ρ : Fin 2 → Matrix A A ℂ := ![rho0, rho1]
  have hρ : ∀ j, IsDensityMatrix (ρ j) := fun j => by fin_cases j <;> simp [ρ, h0, h1]
  have dens : ∀ j, IsDensityMatrix (V * ρ j * Vᴴ) := fun j =>
    ⟨(hρ j).1.mul_mul_conjTranspose_same V, by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, (hρ j).2]⟩
  have hw : ∀ j, 0 ≤ w j := fun j => by fin_cases j <;> simp [w, hp0, hp1]
  have hw1 : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_two]
  have hc := cond_concave w hw hw1 (fun j => V * ρ j * Vᴴ) dens
  have hmix : (p : ℂ) • rho0 + ((1 - p : ℝ) : ℂ) • rho1 = ∑ j, (w j : ℂ) • ρ j := by
    simp only [w, ρ, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have hmixV : ∑ j, (w j : ℂ) • (V * ρ j * Vᴴ) = V * (∑ j, (w j : ℂ) • ρ j) * Vᴴ := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hmixd : (∑ j, (w j : ℂ) • ρ j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => psd_smul (hρ j).1 (hw j)
  rw [hmixV] at hc
  rw [hmix, ge_iff_le, cond_form E hE hmixd, cond_form E hE h0.1, cond_form E hE h1.1]
  simpa [Fin.sum_univ_two, w, ρ] using hc

open QAlgorithms.Papers.Independent.Information100.P08 (PureEnsemble pureAverage) in
theorem pure_ensemble {d : ℕ} (hd : 0 < d) (Phi : Superop (Fin d) (Fin d)) (hPhi : IsChannel Phi)
    (e : PureEnsemble (Fin d)) :
    ∑ j, e.prob j * vnEntropy (Phi (pureDensity (e.vector j))) ≤
      entropyExchange Phi (pureAverage e) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hPhi
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpd : ∀ j, IsDensityMatrix (pureDensity (e.vector j)) := fun j =>
    ⟨pd_psd _, pd_trace _ (e.normalized j)⟩
  have hav : pureAverage e = ∑ j, (e.prob j : ℂ) • pureDensity (e.vector j) := by
    unfold pureAverage
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul]
  have havd : (pureAverage e).PosSemidef := by
    rw [hav]; exact Matrix.posSemidef_sum _ fun j _ => psd_smul (hpd j).1 (e.nonneg j)
  -- output entropy of a pure input equals the entropy of the complementary output
  have hpure : ∀ j, vnEntropy (krausApply E (pureDensity (e.vector j))) =
      vnEntropy (X6CH.comp E (pureDensity (e.vector j))) := by
    intro j
    rw [← dil_out, vn_pure_marginals, dil_pd, trF_stV']
  have hcd : ∀ j, IsDensityMatrix (X6CH.comp E (pureDensity (e.vector j))) := fun j =>
    ⟨comp_psd E (hpd j).1, by
      rw [← trF_stV', trace_trF, trace_mul_comm, ← Matrix.mul_assoc, stV_iso E hE, Matrix.one_mul,
        (hpd j).2]⟩
  have hlin : X6CH.comp E (∑ j, (e.prob j : ℂ) • pureDensity (e.vector j)) =
      ∑ j, (e.prob j : ℂ) • X6CH.comp E (pureDensity (e.vector j)) := by
    simp only [← trF_stV', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact X6CH.trF_sum _ _
  have h := ent_concave e.prob e.nonneg e.total _ hcd
  rw [ee_eq _ havd.isHermitian, sc, sqrt_sq havd, hav, hlin]
  simpa only [hpure] using h

end X6EX


/-! X6: nonnegativity of the input mutual information (via the complementary channel), general
concavity of `S(ρ) - S_e(N, ρ)`, and the Holevo bound `χ(N(ρ_j)) ≤ I(N, Σ w_j ρ_j)`. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6ZC
open Matrix X6SSA X6CH QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo)
open QAlgorithms.Papers.Independent.Information100.P27 (average labelInformation)

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Kraus family of the complementary channel. -/
def cK {K : Type} (E : K → Matrix B A ℂ) : B → Matrix K A ℂ := fun b => of fun k a => E k b a

lemma cK_kraus {K : Type} [Fintype K] (E : K → Matrix B A ℂ) (hE : ∑ k, (E k)ᴴ * E k = 1) :
    ∑ b, (cK E b)ᴴ * cK E b = 1 := by
  rw [← hE]
  ext a a'
  simp only [cK, Matrix.sum_apply, mul_apply, conjTranspose_apply, of_apply]
  exact Finset.sum_comm

lemma cK_apply {K : Type} [Fintype K] (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ) :
    krausApply (cK E) σ = X6CH.comp E σ := by
  ext k k'
  simp only [krausApply, cK, X6CH.comp, Matrix.sum_apply, mul_apply, conjTranspose_apply, of_apply,
    trace, diag_apply, Finset.sum_mul]

lemma cK_comp {K : Type} [Fintype K] (E : K → Matrix B A ℂ) (σ : Matrix A A ℂ) :
    X6CH.comp (cK E) σ = krausApply E σ := by
  ext b b'
  simp only [krausApply, cK, X6CH.comp, Matrix.sum_apply, mul_apply, conjTranspose_apply, of_apply,
    trace, diag_apply, Finset.sum_mul]

/-- `I(N, ρ) ≥ 0`. -/
theorem mi_nonneg [Nonempty A] [Nonempty B] (N : Superop A B) (hN : IsChannel N)
    (ρ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) : 0 ≤ inputMutualInfo N ρ := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set s := cfc Real.sqrt ρ
  have hs : s * sᴴ = ρ := sqrt_sq hρ.1
  have hΨ : trace (s * sᴴ) = 1 := by rw [hs, hρ.2]
  obtain ⟨-, -, -, i4⟩ := ineqs (R := A) s (cK E) (F0 (B := Fin m)) (cK_kraus E hE) F0_kraus hΨ
  simp only [hs, kraus_F0, cK_apply, cK_comp] at i4
  have eN : entropyExchange (krausApply E) ρ = vnEntropy (X6CH.comp E ρ) := by
    rw [ee_eq _ hρ.1.isHermitian, sc, hs]
  unfold inputMutualInfo
  rw [eN]
  linarith

/-- concavity of `S(σ) - S_e(N, σ)` for finite mixtures. -/
theorem concave_fin [Nonempty A] [Nonempty B] {J : Type} [Fintype J] [DecidableEq J]
    (N : Superop A B) (hN : IsChannel N) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (ρ : J → Matrix A A ℂ) (hρ : ∀ j, IsDensityMatrix (ρ j)) :
    ∑ j, w j * (vnEntropy (ρ j) - entropyExchange N (ρ j)) ≤
      vnEntropy (∑ j, (w j : ℂ) • ρ j) - entropyExchange N (∑ j, (w j : ℂ) • ρ j) := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set V := stV E
  have hV := stV_iso E hE
  have dens : ∀ j, IsDensityMatrix (V * ρ j * Vᴴ) := fun j =>
    ⟨(hρ j).1.mul_mul_conjTranspose_same V, by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, (hρ j).2]⟩
  have hc := cond_concave w hw hw1 (fun j => V * ρ j * Vᴴ) dens
  have hmixV : ∑ j, (w j : ℂ) • (V * ρ j * Vᴴ) = V * (∑ j, (w j : ℂ) • ρ j) * Vᴴ := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hmixd : (∑ j, (w j : ℂ) • ρ j).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => psd_smul (hρ j).1 (hw j)
  rw [hmixV] at hc
  rw [X6EX.cond_form E hE hmixd]
  simpa only [X6EX.cond_form E hE (hρ _).1] using hc

lemma chan_dens [Nonempty A] (N : Superop A B) (hN : IsChannel N) (ρ : Matrix A A ℂ)
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (N ρ) := by
  obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
  exact ⟨kraus_psd E hρ.1, by rw [kraus_trace E hE, hρ.2]⟩

lemma li_eq {J : Type} [Fintype J] (w : J → ℝ) (τ : J → Matrix B B ℂ) :
    labelInformation w τ = vnEntropy (∑ j, (w j : ℂ) • τ j) - ∑ j, w j * vnEntropy (τ j) := by
  unfold labelInformation average
  rw [X6CH.vn_any _ inferInstance]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [X6CH.vn_any _ inferInstance]

/-- Holevo bound: `0 ≤ χ({w_j, N ρ_j}) ≤ I(N, Σ w_j ρ_j)`. -/
theorem holevo_le [Nonempty A] [Nonempty B] {J : Type} [Fintype J] [DecidableEq J]
    (N : Superop A B) (hN : IsChannel N) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (ρ : J → Matrix A A ℂ) (hρ : ∀ j, IsDensityMatrix (ρ j)) :
    0 ≤ labelInformation w (fun j => N (ρ j)) ∧
      labelInformation w (fun j => N (ρ j)) ≤ inputMutualInfo N (average w ρ) := by
  have hlin : N (average w ρ) = average w (fun j => N (ρ j)) := by
    obtain ⟨m, E, hm, hE, rfl⟩ := kraus_of_channel hN
    exact kraus_lin E _ ρ
  have hNd := fun j => chan_dens N hN (ρ j) (hρ j)
  constructor
  · rw [li_eq]
    have := ent_concave w hw hw1 _ hNd
    linarith
  · have h1 := concave_fin N hN w hw hw1 ρ hρ
    have h2 : ∀ j, 0 ≤ inputMutualInfo N (ρ j) := fun j => mi_nonneg N hN (ρ j) (hρ j)
    have h3 : 0 ≤ ∑ j, w j * inputMutualInfo N (ρ j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (h2 j)
    rw [li_eq]
    unfold inputMutualInfo at *
    rw [hlin]
    unfold average at *
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h3
    linarith

end X6ZC


/-! X6: additivity of the von Neumann entropy on Kronecker products of density matrices. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6KR
open Matrix X6SSA X6CH QAlgorithms Real

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma spec {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl

lemma unit_iso (U : Matrix.unitaryGroup ι ℂ) : (U : Matrix ι ι ℂ)ᴴ * U = 1 :=
  (Matrix.mem_unitaryGroup_iff'.1 U.2)

theorem vn_kron {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ} (hX : IsDensityMatrix X)
    (hY : IsDensityMatrix Y) : vnEntropy (X ⊗ₖ Y) = vnEntropy X + vnEntropy Y := by
  set U := hX.1.1.eigenvectorUnitary
  set V := hY.1.1.eigenvectorUnitary
  set lam := hX.1.1.eigenvalues
  set μ := hY.1.1.eigenvalues
  set W : Matrix (ι × κ) (ι × κ) ℂ := (U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)
  have hW : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_kronecker, ← mul_kronecker_mul, unit_iso, one_kronecker_one]
  have hXY : X ⊗ₖ Y = W * (diagonal fun p : ι × κ => ((lam p.1 * μ p.2 : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [spec hX.1.1, spec hY.1.1]
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    simp only [W, conjTranspose_kronecker]
    push_cast
    rfl
  have hl : ∀ i, 0 ≤ lam i := hX.1.eigenvalues_nonneg
  have hm : ∀ j, 0 ≤ μ j := hY.1.eigenvalues_nonneg
  have hD : (diagonal fun p : ι × κ => ((lam p.1 * μ p.2 : ℝ) : ℂ)).PosSemidef :=
    PosSemidef.diagonal fun p => by
      simp only [Pi.zero_apply]
      exact_mod_cast mul_nonneg (hl p.1) (hm p.2)
  rw [hXY, vn_iso W hW _ hD, vn_diag', vn_eig' hX.1.1, vn_eig' hY.1.1, Fintype.sum_prod_type]
  have s1 := eig_sum hX.1.1 hX.2
  have s2 := eig_sum hY.1.1 hY.2
  simp only [Real.negMulLog_mul, add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => lam x * negMulLog (μ y) / log 2)]
  simp only [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [← Finset.sum_div] at *
  rw [s2]
  have : ∑ x, lam x = 1 := s1
  simp only [Finset.sum_mul, Finset.mul_sum] at *
  rw [← Finset.sum_mul, this]
  ring

end X6KR


/-! X6: every extension of a pure state is a product, and the conditional mutual information
of `ψψ* ⊗ τ` is `2 S(A)`. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6PE
open Matrix X6SSA X6CH QAlgorithms Real

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

lemma norm_sum (ψ : EuclideanSpace ℂ X) (hψ : ‖ψ‖ = 1) : ∑ x, conj (ψ x) * ψ x = 1 := by
  have h := pd_trace ψ hψ
  rw [← h]
  simp [trace, pureDensity, mul_comm]

/-- an extension of a pure state is a product. -/
theorem prod_ext (ψ : EuclideanSpace ℂ X) (hψ : ‖ψ‖ = 1) (ω : Matrix (X × E) (X × E) ℂ)
    (hω : ω.PosSemidef) (hr : traceRight ω = pureDensity ψ) :
    ω = pureDensity ψ ⊗ₖ traceLeft ω := by
  have hn := norm_sum ψ hψ
  set r : X → X → ℂ := fun y x => (if x = y then 1 else 0) - conj (ψ y) * ψ x
  have hr0 : ∀ y, ∑ x, conj (ψ x) * r y x = 0 := by
    intro y
    simp only [r, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show ∑ x, conj (ψ x) * (conj (ψ y) * ψ x) = conj (ψ y) * ∑ x, conj (ψ x) * ψ x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hn, mul_one, sub_self]
  set v : X → E → (X × E → ℂ) := fun y e' p => if p.2 = e' then r y p.1 else 0
  have hrω : ∀ x x', ∑ e, ω (x, e) (x', e) = ψ x * conj (ψ x') := by
    intro x x'
    have := congrFun (congrFun hr x) x'
    simpa [traceRight, pureDensity] using this
  have hterm : ∀ y e', star (v y e') ⬝ᵥ ω *ᵥ v y e' =
      ∑ x, ∑ x', conj (r y x) * ω (x, e') (x', e') * r y x' := by
    intro y e'
    simp only [dotProduct, mulVec, v, Fintype.sum_prod_type, Pi.star_apply, RCLike.star_def,
      apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single e' (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    exact Finset.sum_congr rfl fun x' _ => by ring
  have hsum : ∀ y, ∑ e', star (v y e') ⬝ᵥ ω *ᵥ v y e' = 0 := by
    intro y
    simp only [hterm]
    rw [Finset.sum_comm]
    have : ∀ x, ∑ e', ∑ x', conj (r y x) * ω (x, e') (x', e') * r y x' =
        conj (r y x) * ψ x * ∑ x', conj (ψ x') * r y x' := by
      intro x
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hrω]
      ring
    simp only [this, hr0, mul_zero, Finset.sum_const_zero]
  have hz : ∀ y e', ω *ᵥ v y e' = 0 := by
    intro y e'
    rw [← hω.dotProduct_mulVec_zero_iff]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hω.dotProduct_mulVec_nonneg _)).1
      (hsum y) e' (Finset.mem_univ _)
  set g : X → E → E → ℂ := fun x e e' => ∑ y', ω (x, e) (y', e') * ψ y'
  have h1 : ∀ x e y e', ω (x, e) (y, e') = conj (ψ y) * g x e e' := by
    intro x e y e'
    have := congrFun (hz y e') (x, e)
    simp only [mulVec, dotProduct, v, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply, r, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq'] at this
    simp only [g, Finset.mul_sum]
    rw [sub_eq_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun y' _ => by ring
  have herm : ∀ p q, ω p q = conj (ω q p) := fun p q => by
    have := congrFun (congrFun hω.1 p) q
    rw [conjTranspose_apply] at this
    rw [← this]; rfl
  set c : E → E → ℂ := fun e e' => ∑ y', conj (g y' e' e) * ψ y'
  have h2 : ∀ x e e', g x e e' = ψ x * c e e' := by
    intro x e e'
    simp only [g, c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [herm, h1, map_mul, Complex.conj_conj]
    ring
  have h3 : ∀ x e y e', ω (x, e) (y, e') = ψ x * conj (ψ y) * c e e' := by
    intro x e y e'; rw [h1, h2]; ring
  have htl : ∀ e e', traceLeft ω e e' = c e e' := by
    intro e e'
    simp only [traceLeft, of_apply, h3]
    rw [← Finset.sum_mul]
    rw [show ∑ x, ψ x * conj (ψ x) = ∑ x, conj (ψ x) * ψ x from
      Finset.sum_congr rfl fun x _ => mul_comm _ _, hn, one_mul]
  ext ⟨x, e⟩ ⟨y, e'⟩
  rw [kronecker_apply, htl, h3]
  simp [pureDensity]

end X6PE


/-! X6: `I(A:B|E)` of `ψψ* ⊗ τ` equals `2 S(A)`. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6PE
open Matrix X6SSA X6CH QAlgorithms Real

lemma tr_dens {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {ρ : Matrix (A × K) (A × K) ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (trR ρ) := by
  have h2 : trR ρ = trF (reindex (Equiv.prodComm A K) (Equiv.prodComm A K) ρ) := by ext; rfl
  refine ⟨?_, ?_⟩
  · rw [h2]; exact trF_psd (by rw [reindex_apply]; exact hρ.1.submatrix _)
  · rw [h2, trace_trF, trace_reind, hρ.2]

lemma tl_dens {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    {ρ : Matrix (A × K) (A × K) ℂ} (hρ : IsDensityMatrix ρ) : IsDensityMatrix (trF ρ) :=
  ⟨trF_psd hρ.1, by rw [trace_trF, hρ.2]⟩

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

theorem cmi_prod (ψ : EuclideanSpace ℂ (A × B)) (hψ : ‖ψ‖ = 1) (τ : Matrix E E ℂ)
    (hτ : IsDensityMatrix τ) :
    QAlgorithms.Papers.Independent.Dependency50.P19.conditionalMutual (pureDensity ψ ⊗ₖ τ) =
      2 * vnEntropy (traceRight (pureDensity ψ)) := by
  have hP : IsDensityMatrix (pureDensity ψ) := ⟨pd_psd ψ, pd_trace ψ hψ⟩
  have hA : IsDensityMatrix (traceRight (pureDensity ψ)) := tr_dens hP
  have hB : IsDensityMatrix (traceLeft (pureDensity ψ)) := tl_dens hP
  unfold QAlgorithms.Papers.Independent.Dependency50.P19.conditionalMutual
  simp only []
  have e1 : (fun i j : A × E => ∑ b, (pureDensity ψ ⊗ₖ τ) ((i.1, b), i.2) ((j.1, b), j.2)) =
      traceRight (pureDensity ψ) ⊗ₖ τ := by
    ext i j; simp [kronecker_apply, traceRight, Finset.sum_mul]
  have e2 : (fun i j : B × E => ∑ a, (pureDensity ψ ⊗ₖ τ) ((a, i.1), i.2) ((a, j.1), j.2)) =
      traceLeft (pureDensity ψ) ⊗ₖ τ := by
    ext i j; simp [kronecker_apply, traceLeft, Finset.sum_mul]
  have e3 : traceLeft (pureDensity ψ ⊗ₖ τ) = τ := by
    ext e e'
    have := hP.2
    simp only [traceLeft, of_apply, kronecker_apply, ← Finset.sum_mul]
    rw [show ∑ p, pureDensity ψ p p = trace (pureDensity ψ) from rfl, this, one_mul]
  rw [e1, e2, e3, X6KR.vn_kron hA hτ, X6KR.vn_kron hB hτ, X6KR.vn_kron hP hτ,
    vn_pd_zero ψ hP.2]
  have := vn_pure_marginals ψ
  change vnEntropy (traceRight (pureDensity ψ)) = vnEntropy (traceLeft (pureDensity ψ)) at this
  rw [← this]
  ring

end X6PE


/-! X6: weak monotonicity `S(A) + S(E) ≤ S(AB) + S(BE)` for a density on `(A × B) × E`,
from SSA applied to the canonical purification. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6WM
open Matrix X6SSA X6CH QAlgorithms

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma vn_any' {ι : Type*} [Fintype ι] (d d' : DecidableEq ι) (M : Matrix ι ι ℂ) :
    @vnEntropy ι _ d M = @vnEntropy ι _ d' M := by
  cases Subsingleton.elim d d'; rfl

/-- the purification vector `w (x, r) = √σ x r`. -/
def pv {X : Type*} [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ) : EuclideanSpace ℂ (X × X) :=
  WithLp.toLp 2 fun p => cfc Real.sqrt σ p.1 p.2

lemma pv_sum {X : Type*} [Fintype X] [DecidableEq X] {σ : Matrix X X ℂ} (hσ : σ.PosSemidef)
    (x x' : X) : ∑ r, pureDensity (pv σ) (x, r) (x', r) = σ x x' := by
  have h := congrFun (congrFun (sqrt_sq hσ) x) x'
  rw [← h, mul_apply]
  simp [pureDensity, pv, conjTranspose_apply]

/-- the four splittings. -/
def Φ : ((A × B) × E) × ((A × B) × E) ≃ (((A × B) × E) × (B × E)) × A where
  toFun p := ((p.2, (p.1.1.2, p.1.2)), p.1.1.1)
  invFun q := (((q.2, q.1.2.1), q.1.2.2), q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

def ΦAB : ((A × B) × E) × ((A × B) × E) ≃ (A × B) × (E × ((A × B) × E)) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun q := ((q.1, q.2.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ΦBE : ((A × B) × E) × ((A × B) × E) ≃ (B × E) × (A × ((A × B) × E)) where
  toFun p := ((p.1.1.2, p.1.2), (p.1.1.1, p.2))
  invFun q := (((q.2.1, q.1.1), q.1.2), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ΦE : ((A × B) × E) × ((A × B) × E) ≃ E × ((A × B) × ((A × B) × E)) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ΦA : ((A × B) × E) × ((A × B) × E) ≃ A × ((B × E) × ((A × B) × E)) where
  toFun p := (p.1.1.1, ((p.1.1.2, p.1.2), p.2))
  invFun q := (((q.1, q.2.1.1), q.2.1.2), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem wm [Nonempty A] [Nonempty B] [Nonempty E] (σ : Matrix ((A × B) × E) ((A × B) × E) ℂ)
    (hσ : σ.PosSemidef) (htr : trace σ = 1) :
    vnEntropy (traceRight (traceRight σ)) + vnEntropy (traceLeft σ) ≤
      vnEntropy (traceRight σ) +
        vnEntropy (Matrix.of fun p q : B × E => ∑ a, σ ((a, p.1), p.2) ((a, q.1), q.2)) := by
  have : Nonempty ((A × B) × E) := inferInstance
  set P := pureDensity (pv σ)
  have hP : P.PosSemidef := pd_psd _
  have hPt : trace P = 1 := by
    rw [← htr, trace, trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => pv_sum hσ x x
  have eAB : marg ΦAB P = traceRight σ := by
    ext x x'
    simp only [traceRight, traceLeft, of_apply]
    simp_rw [← pv_sum hσ]
    simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type, ΦAB, Equiv.coe_fn_symm_mk, P]
  have eBE : marg ΦBE P = Matrix.of fun p q : B × E => ∑ a, σ ((a, p.1), p.2) ((a, q.1), q.2) := by
    ext x x'
    simp only [traceRight, traceLeft, of_apply]
    simp_rw [← pv_sum hσ]
    simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type, ΦBE, Equiv.coe_fn_symm_mk, P]
  have eE : marg ΦE P = traceLeft σ := by
    ext x x'
    simp only [traceRight, traceLeft, of_apply]
    simp_rw [← pv_sum hσ]
    simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type, ΦE, Equiv.coe_fn_symm_mk, P]
  have eA : marg ΦA P = traceRight (traceRight σ) := by
    ext x x'
    simp only [traceRight, traceLeft, of_apply]
    simp_rw [← pv_sum hσ]
    simp only [marg, trR, reindex_apply, submatrix_apply, of_apply, Fintype.sum_prod_type, ΦA, Equiv.coe_fn_symm_mk, P]
  have h := ssa_split (Φ (A := A) (B := B) (E := E)) P hP hPt
  rw [pure_comp ((Φ (A := A) (B := B) (E := E)).trans r21), pure_comp (Φ (A := A) (B := B) (E := E))] at h
  rw [vn_marg_eq ΦAB (((Φ (A := A) (B := B) (E := E)).trans r21).trans (Equiv.prodComm _ _)) ?_ ?_ hP,
    vn_marg_eq ΦBE ((Φ (A := A) (B := B) (E := E)).trans r31) ?_ ?_ hP,
    vn_marg_eq ΦE ((Φ (A := A) (B := B) (E := E)).trans r1) ?_ ?_ hP,
    vn_marg_eq ΦA ((Φ (A := A) (B := B) (E := E)).trans (Equiv.prodComm _ _)) ?_ ?_ hP,
    eAB, eBE, eE, eA] at h
  · linarith
  all_goals intro ω ω'
  all_goals simp only [Φ, ΦAB, ΦBE, ΦE, ΦA, r21, r31, r1, Equiv.coe_fn_mk, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.ext_iff, Equiv.refl_apply]
  all_goals (try simp)
  all_goals (try tauto)

end X6WM


/-! X6: `I(A:B|E) ≥ I(A:B) - S(AB)` for any extension, from SSA and weak monotonicity. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6SQ
open Matrix X6SSA X6CH QAlgorithms

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

/-- the `BE` marginal. -/
def mBE (σ : Matrix ((A × B) × E) ((A × B) × E) ℂ) : Matrix (B × E) (B × E) ℂ :=
  of fun p q => ∑ a, σ ((a, p.1), p.2) ((a, q.1), q.2)

/-- the `AE` marginal. -/
def mAE (σ : Matrix ((A × B) × E) ((A × B) × E) ℂ) : Matrix (A × E) (A × E) ℂ :=
  of fun p q => ∑ b, σ ((p.1, b), p.2) ((q.1, b), q.2)

def eB : (A × B) × E ≃ A × (E × B) where
  toFun x := (x.1.1, (x.2, x.1.2))
  invFun y := ((y.1, y.2.2), y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def eS : (A × B) × E ≃ (B × A) × E where
  toFun x := ((x.1.2, x.1.1), x.2)
  invFun y := ((y.1.2, y.1.1), y.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma marg_herm {σ : Matrix ((A × B) × E) ((A × B) × E) ℂ} (hσ : σ.PosSemidef) :
    (mBE σ).IsHermitian := by
  ext p q
  simp only [mBE, conjTranspose_apply, of_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrFun (congrFun hσ.1 _) _

/-- SSA with `B` in the middle: `S(B) + S(ABE) ≤ S(AB) + S(BE)`. -/
lemma ssaB [Nonempty A] [Nonempty B] [Nonempty E] (σ : Matrix ((A × B) × E) ((A × B) × E) ℂ)
    (hσ : σ.PosSemidef) (htr : trace σ = 1) :
    vnEntropy (traceLeft (traceRight σ)) + vnEntropy σ ≤
      vnEntropy (traceRight σ) + vnEntropy (mBE σ) := by
  set ρ := reindex eB eB σ
  have hρ : ρ.PosSemidef := by simp only [ρ, reindex_apply]; exact hσ.submatrix _
  have hρt : trace ρ = 1 := by simp only [ρ]; rw [trace_reind, htr]
  have h := ssa ρ hρ hρt
  have e1 : trB ρ = traceRight σ := by
    ext p q; simp [trB, ρ, eB, traceRight]
  have e2 : trF ρ = reindex (Equiv.prodComm B E) (Equiv.prodComm B E) (mBE σ) := by
    ext p q; simp [trF, ρ, eB, mBE]
  have e3 : trF (trF ρ) = traceLeft (traceRight σ) := by
    ext p q; simp [trF, ρ, eB, traceLeft, traceRight]; exact Finset.sum_comm
  have e4 : vnEntropy ρ = vnEntropy σ := vn_reind _ _ hσ.1
  rw [e1, e3, e2, e4, vn_reind _ _ (marg_herm hσ)] at h
  linarith

/-- `S(A) + S(B) - 2 S(AB) ≤ I(A:B|E)`. -/
theorem key [Nonempty A] [Nonempty B] [Nonempty E] (σ : Matrix ((A × B) × E) ((A × B) × E) ℂ)
    (hσ : σ.PosSemidef) (htr : trace σ = 1) :
    vnEntropy (traceRight (traceRight σ)) + vnEntropy (traceLeft (traceRight σ)) -
        2 * vnEntropy (traceRight σ) ≤
      vnEntropy (mAE σ) + vnEntropy (mBE σ) - vnEntropy (traceLeft σ) - vnEntropy σ := by
  set τ := reindex eS eS σ
  have hτ : τ.PosSemidef := by simp only [τ, reindex_apply]; exact hσ.submatrix _
  have hτt : trace τ = 1 := by simp only [τ]; rw [trace_reind, htr]
  have h1 := ssaB σ hσ htr
  have h2 := ssaB τ hτ hτt
  have h3 := X6WM.wm σ hσ htr
  have h4 := X6WM.wm τ hτ hτt
  have hAB : (traceRight σ).IsHermitian := by
    ext p q
    simp only [traceRight, conjTranspose_apply, of_apply, star_sum]
    exact Finset.sum_congr rfl fun e _ => congrFun (congrFun hσ.1 _) _
  have f1 : traceRight τ = reindex (Equiv.prodComm A B) (Equiv.prodComm A B) (traceRight σ) := by
    ext p q; simp [τ, eS, traceRight]; rfl
  have f2 : traceLeft (traceRight τ) = traceRight (traceRight σ) := by
    ext p q; simp [τ, eS, traceLeft, traceRight]
  have f3 : traceRight (traceRight τ) = traceLeft (traceRight σ) := by
    ext p q; simp [τ, eS, traceLeft, traceRight]
  have f4 : mBE τ = mAE σ := by ext p q; simp [τ, eS, mBE, mAE]
  have f5 : traceLeft τ = traceLeft σ := by
    ext p q; simp [τ, eS, traceLeft, Fintype.sum_prod_type]; exact Finset.sum_comm
  have f6 : vnEntropy τ = vnEntropy σ := vn_reind _ _ hσ.1
  have f7 : (Matrix.of fun p q : B × E => ∑ a, σ ((a, p.1), p.2) ((a, q.1), q.2)) = mBE σ := rfl
  have f8 : (Matrix.of fun p q : A × E => ∑ b, τ ((b, p.1), p.2) ((b, q.1), q.2)) = mAE σ := by
    rw [← f4]; rfl
  rw [f2, f1, f4, f6, vn_reind _ _ hAB] at h2
  rw [f3, f5, f8, f1, vn_reind _ _ hAB] at h4
  rw [f7] at h3
  linarith

end X6SQ


/-! X6: squashed entanglement is at most the entanglement of formation. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6EF
open Matrix X6SSA X6CH QAlgorithms Real
open QAlgorithms.Papers.Independent.Information100.P08 (PureEnsemble pureAverage formation pureRoof)
open QAlgorithms.Papers.Independent.Dependency50.P19 (squashed conditionalMutual)

/-- every density matrix has a pure-state ensemble decomposition. -/
lemma ens_exists {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ρ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) : ∃ e : PureEnsemble I, pureAverage e = ρ := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ.1
  obtain ⟨i0⟩ := ‹Nonempty I›
  set p : Fin m → ℝ := fun i => ∑ a, ‖v i a‖ ^ 2
  have hp0 : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpc : ∀ i, ((p i : ℝ) : ℂ) = ∑ a, v i a * conj (v i a) := by
    intro i
    simp only [p, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hvz : ∀ i, p i = 0 → v i = 0 := by
    intro i hi
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v i a‖).1 hi a
      (Finset.mem_univ _)
    simpa using this
  set ψ : Fin m → EuclideanSpace ℂ I := fun i =>
    if p i = 0 then EuclideanSpace.single i0 1 else WithLp.toLp 2 ((Real.sqrt (p i))⁻¹ • v i)
  have hnorm : ∀ i, ‖ψ i‖ = 1 := by
    intro i
    by_cases h : p i = 0
    · simp [ψ, h]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm h)
      simp only [ψ, h, if_false]
      rw [EuclideanSpace.norm_eq]
      simp only [PiLp.toLp_apply, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hpos), inv_pow,
        Real.sq_sqrt hpos.le]
      change Real.sqrt ((p i)⁻¹ * p i) = 1
      rw [inv_mul_cancel₀ h, Real.sqrt_one]
  have hterm : ∀ i, (p i : ℝ) • pureDensity (ψ i) = vecMulVec (v i) (star (v i)) := by
    intro i
    by_cases h : p i = 0
    · rw [h, hvz i h]; simp
    · have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm h)
      ext a b
      simp only [ψ, h, if_false, pureDensity, of_apply, PiLp.toLp_apply, Pi.smul_apply,
        smul_eq_mul, vecMulVec_apply, Pi.star_apply, RCLike.star_def, Matrix.smul_apply,
        map_mul, Complex.conj_ofReal]
      rw [Complex.real_smul]
      have hs : ((Real.sqrt (p i))⁻¹ : ℂ) * ((Real.sqrt (p i))⁻¹ : ℂ) * (p i : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ h, Complex.ofReal_one]
      simp only [Complex.real_smul, map_inv₀, Complex.conj_ofReal, map_mul, Complex.ofReal_inv] at *
      linear_combination (v i a * conj (v i b)) * hs
  have htot : ∑ i, p i = 1 := by
    have h1 := hρ.2
    rw [hv, trace_sum] at h1
    have : ((∑ i, p i : ℝ) : ℂ) = 1 := by
      rw [← h1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpc]; simp [trace, vecMulVec_apply]
    exact_mod_cast this
  refine ⟨⟨m, p, ψ, hp0, htot, hnorm⟩, ?_⟩
  simp only [pureAverage]
  rw [hv]
  exact Finset.sum_congr rfl fun i _ => hterm i

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Nonempty A] [Nonempty B]

/-- the classical-flag extension of a pure-state ensemble. -/
def flagExt (e : PureEnsemble (A × B)) : Matrix ((A × B) × Fin e.size) ((A × B) × Fin e.size) ℂ :=
  blockDiagonal fun x => ((e.prob x : ℝ) : ℂ) • pureDensity (e.vector x)

lemma flag_dens (e : PureEnsemble (A × B)) : IsDensityMatrix (flagExt e) := by
  refine ⟨blk_psd _ fun x => psd_smul (pd_psd _) (e.nonneg x), ?_⟩
  rw [flagExt, trace_blockDiagonal]
  simp only [trace_smul, pd_trace _ (e.normalized _), smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, e.total, Complex.ofReal_one]

lemma flag_marg (e : PureEnsemble (A × B)) : traceRight (flagExt e) = pureAverage e := by
  ext i j
  simp only [traceRight, flagExt, of_apply, blockDiagonal_apply, if_true, pureAverage,
    Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  rfl

lemma flag_cmi (e : PureEnsemble (A × B)) :
    conditionalMutual (flagExt e) =
      2 * ∑ x, e.prob x * vnEntropy (traceRight (pureDensity (e.vector x))) := by
  have hP : ∀ x, IsDensityMatrix (pureDensity (e.vector x)) := fun x =>
    ⟨pd_psd _, pd_trace _ (e.normalized x)⟩
  have hA : ∀ x, IsDensityMatrix (traceRight (pureDensity (e.vector x))) := fun x =>
    X6PE.tr_dens (hP x)
  have hB : ∀ x, IsDensityMatrix (traceLeft (pureDensity (e.vector x))) := fun x =>
    X6PE.tl_dens (hP x)
  unfold conditionalMutual
  simp only []
  have e1 : (fun i j : A × Fin e.size => ∑ b, flagExt e ((i.1, b), i.2) ((j.1, b), j.2)) =
      blockDiagonal fun x => ((e.prob x : ℝ) : ℂ) • traceRight (pureDensity (e.vector x)) := by
    ext ⟨a, k⟩ ⟨a', k'⟩
    by_cases hk : k = k' <;> simp [flagExt, blockDiagonal_apply, hk, traceRight, Finset.mul_sum]
  have e2 : (fun i j : B × Fin e.size => ∑ a, flagExt e ((a, i.1), i.2) ((a, j.1), j.2)) =
      blockDiagonal fun x => ((e.prob x : ℝ) : ℂ) • traceLeft (pureDensity (e.vector x)) := by
    ext ⟨b, k⟩ ⟨b', k'⟩
    by_cases hk : k = k' <;> simp [flagExt, blockDiagonal_apply, hk, traceLeft, Finset.mul_sum]
  have e3 : traceLeft (flagExt e) = diagonal fun x => ((e.prob x : ℝ) : ℂ) := by
    ext k k'
    by_cases hk : k = k'
    · subst hk
      have := pd_trace _ (e.normalized k)
      simp only [traceLeft, flagExt, of_apply, blockDiagonal_apply, if_true, diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show ∑ p, pureDensity (e.vector k) p p = trace (pureDensity (e.vector k)) from rfl,
        this, mul_one]
    · simp [traceLeft, flagExt, blockDiagonal_apply, hk, diagonal_apply_ne _ hk]
  rw [e1, e2, e3, vn_diag', flagExt,
    blk_ent _ e.nonneg _ (fun x => (hA x).1) (fun x => (hA x).2),
    blk_ent _ e.nonneg _ (fun x => (hB x).1) (fun x => (hB x).2),
    blk_ent _ e.nonneg _ (fun x => (hP x).1) (fun x => (hP x).2)]
  simp only [vn_pd_zero _ (hP _).2, mul_zero, Finset.sum_const_zero, add_zero]
  have hm : ∀ x, vnEntropy (traceLeft (pureDensity (e.vector x))) =
      vnEntropy (traceRight (pureDensity (e.vector x))) := fun x =>
    (vn_pure_marginals (e.vector x)).symm
  simp only [hm]
  rw [← Finset.sum_div]
  ring

theorem sq_le_ef {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    squashed ρ ≤ formation ρ := by
  unfold formation pureRoof
  obtain ⟨e0, he0⟩ := ens_exists hρ
  refine le_csInf ⟨_, e0, he0, rfl⟩ ?_
  rintro r ⟨e, he, rfl⟩
  have hn : 0 < e.size := by
    rcases Nat.eq_zero_or_pos e.size with h | h
    · have := e.total
      have hs : ∀ (f : Fin e.size → ℝ), ∑ x, f x = 0 := fun f => by
        rw [Finset.univ_eq_empty_iff.2 (by rw [h]; exact Fin.isEmpty')]; simp
      rw [hs] at this; exact absurd this zero_ne_one
    · exact h
  have hmem : conditionalMutual (flagExt e) / 2 ∈ {x : ℝ | ∃ n : ℕ, 0 < n ∧
      ∃ S : Matrix ((A × B) × Fin n) ((A × B) × Fin n) ℂ,
        IsDensityMatrix S ∧ traceRight S = ρ ∧ x = conditionalMutual S / 2} :=
    ⟨e.size, hn, flagExt e, flag_dens e, by rw [flag_marg, he], rfl⟩
  have hbdd : BddBelow {x : ℝ | ∃ n : ℕ, 0 < n ∧
      ∃ S : Matrix ((A × B) × Fin n) ((A × B) × Fin n) ℂ,
        IsDensityMatrix S ∧ traceRight S = ρ ∧ x = conditionalMutual S / 2} := by
    refine ⟨(vnEntropy (traceRight ρ) + vnEntropy (traceLeft ρ) - 2 * vnEntropy ρ) / 2, ?_⟩
    rintro x ⟨n, hn', S, hS, hSr, rfl⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
    have h := X6SQ.key S hS.1 hS.2
    rw [hSr] at h
    have h' : vnEntropy (traceRight ρ) + vnEntropy (traceLeft ρ) - 2 * vnEntropy ρ ≤
        vnEntropy (fun i j : A × Fin n => ∑ b, S ((i.1, b), i.2) ((j.1, b), j.2)) +
        vnEntropy (fun i j : B × Fin n => ∑ a, S ((a, i.1), i.2) ((a, j.1), j.2)) -
        vnEntropy (traceLeft S) - vnEntropy S := h
    unfold conditionalMutual
    exact div_le_div_of_nonneg_right h' two_pos.le
  have := csInf_le hbdd hmem
  unfold squashed
  rw [flag_cmi] at this
  linarith

end X6EF


/-! X6: entanglement of formation — invariance under local relabelings and subadditivity
under tensor products (product ensembles). -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6RF
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P08

section relabel
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A]
  [DecidableEq B] [DecidableEq A'] [DecidableEq B']

/-- the feasible scores of the formation roof. -/
def scoreSet (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {r | ∃ e : PureEnsemble (A × B), pureAverage e = ρ ∧
    r = ∑ x, e.prob x * vnEntropy (traceRight (pureDensity (e.vector x)))}

lemma form_eq (ρ : Matrix (A × B) (A × B) ℂ) : formation ρ = sInf (scoreSet ρ) := rfl

/-- relabel a bipartite vector by local bijections. -/
def rv (eA : A' ≃ A) (eB : B' ≃ B) (v : EuclideanSpace ℂ (A × B)) : EuclideanSpace ℂ (A' × B') :=
  WithLp.toLp 2 fun p => v (eA p.1, eB p.2)

lemma rv_norm (eA : A' ≃ A) (eB : B' ≃ B) (v : EuclideanSpace ℂ (A × B)) : ‖rv eA eB v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (eA.prodCongr eB) (fun p => ‖v p‖ ^ 2)

lemma rv_trR (eA : A' ≃ A) (eB : B' ≃ B) (v : EuclideanSpace ℂ (A × B)) :
    traceRight (pureDensity (rv eA eB v)) = reindex eA.symm eA.symm (traceRight (pureDensity v)) := by
  ext a a'
  simp only [traceRight, pureDensity, rv, of_apply, reindex_apply, submatrix_apply,
    Equiv.symm_symm]
  exact Equiv.sum_comp eB (fun b => v (eA a, b) * conj (v (eA a', b)))

lemma trR_herm (v : EuclideanSpace ℂ (A × B)) : (traceRight (pureDensity v)).IsHermitian := by
  ext a a'
  simp only [traceRight, pureDensity, of_apply, conjTranspose_apply, star_sum, star_mul',
    RCLike.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

lemma rv_score (eA : A' ≃ A) (eB : B' ≃ B) (v : EuclideanSpace ℂ (A × B)) :
    vnEntropy (traceRight (pureDensity (rv eA eB v))) = vnEntropy (traceRight (pureDensity v)) := by
  rw [rv_trR]; exact X6SSA.vn_reind _ _ (trR_herm v)

lemma set_sub (eA : A' ≃ A) (eB : B' ≃ B) {ρ : Matrix (A × B) (A × B) ℂ}
    {ρ' : Matrix (A' × B') (A' × B') ℂ}
    (h : ∀ p q, ρ' p q = ρ (eA p.1, eB p.2) (eA q.1, eB q.2)) : scoreSet ρ ⊆ scoreSet ρ' := by
  rintro r ⟨e, he, rfl⟩
  refine ⟨⟨e.size, e.prob, fun x => rv eA eB (e.vector x), e.nonneg, e.total,
    fun x => (rv_norm _ _ _).trans (e.normalized x)⟩, ?_, ?_⟩
  · ext p q
    rw [h, ← he]
    simp [pureAverage, Matrix.sum_apply, pureDensity, rv]
  · simp only [rv_score]

theorem form_relabel (eA : A' ≃ A) (eB : B' ≃ B) {ρ : Matrix (A × B) (A × B) ℂ}
    {ρ' : Matrix (A' × B') (A' × B') ℂ}
    (h : ∀ p q, ρ' p q = ρ (eA p.1, eB p.2) (eA q.1, eB q.2)) :
    formation ρ' = formation ρ ∧ ((scoreSet ρ).Nonempty → (scoreSet ρ').Nonempty) := by
  have h' : ∀ p q, ρ p q = ρ' (eA.symm p.1, eB.symm p.2) (eA.symm q.1, eB.symm q.2) := by
    intro p q; rw [h]; simp
  have e1 := set_sub eA eB h
  have e2 := set_sub eA.symm eB.symm h'
  exact ⟨by rw [form_eq, form_eq, e1.antisymm e2], fun hn => hn.mono e1⟩

end relabel

end X6RF


/-! X6: subadditivity of the entanglement of formation under tensor products. -/

open scoped ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6RF
open Matrix QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P08

lemma vn_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : 0 ≤ vnEntropy ρ := by
  rw [X6CH.vn_eig' hρ.1.1]
  refine Finset.sum_nonneg fun i _ => div_nonneg (Real.negMulLog_nonneg (hρ.1.eigenvalues_nonneg i)
    ?_) (Real.log_nonneg (by norm_num))
  rw [← X6CH.eig_sum hρ.1.1 hρ.2]
  exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma pd_trace_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (h : trace (pureDensity v) = 1) :
    ‖v‖ = 1 := by
  have h2 := EuclideanSpace.norm_sq_eq v
  have h3 : ∑ p, ‖v p‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    simp only [trace, diag_apply, pureDensity, of_apply, Complex.mul_conj, Complex.re_sum,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at this
    simpa using this
  rw [h3] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A]
  [DecidableEq B] [DecidableEq A'] [DecidableEq B']

lemma trR_dens (v : EuclideanSpace ℂ (A × B)) (hv : ‖v‖ = 1) :
    IsDensityMatrix (traceRight (pureDensity v)) := by
  let M : Matrix A B ℂ := of fun a b => v (a, b)
  have e : traceRight (pureDensity v) = M * Mᴴ := by
    ext a a'
    simp [traceRight, pureDensity, M, mul_apply, conjTranspose_apply]
  refine ⟨e ▸ posSemidef_self_mul_conjTranspose M, ?_⟩
  rw [← X6CH.pd_trace v hv]
  simp [trace, traceRight, Fintype.sum_prod_type]

lemma score_nonneg (v : EuclideanSpace ℂ (A × B)) (hv : ‖v‖ = 1) :
    0 ≤ vnEntropy (traceRight (pureDensity v)) := vn_nonneg' (trR_dens v hv)

lemma scoreSet_nonneg (ρ : Matrix (A × B) (A × B) ℂ) : ∀ r ∈ scoreSet ρ, 0 ≤ r := by
  rintro r ⟨e, -, rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (e.nonneg x) (score_nonneg _ (e.normalized x))

lemma form_nonneg (ρ : Matrix (A × B) (A × B) ℂ) : 0 ≤ formation ρ :=
  Real.sInf_nonneg (scoreSet_nonneg ρ)

/-- local tensor product with the bipartition `(A A') | (B B')`. -/
def tens (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (A' × B') (A' × B') ℂ) :
    Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ :=
  of fun p q => ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * σ (p.1.2, p.2.2) (q.1.2, q.2.2)

def tv (ψ : EuclideanSpace ℂ (A × B)) (φ : EuclideanSpace ℂ (A' × B')) :
    EuclideanSpace ℂ ((A × A') × (B × B')) :=
  WithLp.toLp 2 fun p => ψ (p.1.1, p.2.1) * φ (p.1.2, p.2.2)

lemma tv_pd (ψ : EuclideanSpace ℂ (A × B)) (φ : EuclideanSpace ℂ (A' × B')) :
    pureDensity (tv ψ φ) = tens (pureDensity ψ) (pureDensity φ) := by
  ext p q; simp [pureDensity, tv, tens]; ring

lemma trace_tens (X : Matrix (A × B) (A × B) ℂ) (Y : Matrix (A' × B') (A' × B') ℂ) :
    trace (tens X Y) = trace X * trace Y := by
  simp only [trace, diag_apply, tens, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tv_norm (ψ : EuclideanSpace ℂ (A × B)) (φ : EuclideanSpace ℂ (A' × B')) (hψ : ‖ψ‖ = 1)
    (hφ : ‖φ‖ = 1) : ‖tv ψ φ‖ = 1 := by
  refine pd_trace_norm _ ?_
  rw [tv_pd, trace_tens, X6CH.pd_trace ψ hψ, X6CH.pd_trace φ hφ, one_mul]

lemma trR_tens (X : Matrix (A × B) (A × B) ℂ) (Y : Matrix (A' × B') (A' × B') ℂ) :
    traceRight (tens X Y) = traceRight X ⊗ₖ traceRight Y := by
  ext p q
  simp only [traceRight, tens, of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

lemma tens_sum {I J : Type} [Fintype I] [Fintype J] (p : I → ℝ) (X : I → Matrix (A × B) (A × B) ℂ)
    (q : J → ℝ) (Y : J → Matrix (A' × B') (A' × B') ℂ) :
    tens (∑ i, p i • X i) (∑ j, q j • Y j) = ∑ i, ∑ j, (p i * q j) • tens (X i) (Y j) := by
  ext u w
  simp only [tens, of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- the product ensemble. -/
def prodEns (e : PureEnsemble (A × B)) (e' : PureEnsemble (A' × B')) :
    PureEnsemble ((A × A') × (B × B')) where
  size := e.size * e'.size
  prob k := e.prob (finProdFinEquiv.symm k).1 * e'.prob (finProdFinEquiv.symm k).2
  vector k := tv (e.vector (finProdFinEquiv.symm k).1) (e'.vector (finProdFinEquiv.symm k).2)
  nonneg k := mul_nonneg (e.nonneg _) (e'.nonneg _)
  total := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun ij => e.prob ij.1 * e'.prob ij.2),
      Fintype.sum_prod_type, ← Finset.sum_mul_sum, e.total, e'.total, one_mul]
  normalized k := tv_norm _ _ (e.normalized _) (e'.normalized _)

lemma prodEns_avg (e : PureEnsemble (A × B)) (e' : PureEnsemble (A' × B')) :
    pureAverage (prodEns e e') = tens (pureAverage e) (pureAverage e') := by
  unfold pureAverage
  rw [tens_sum]
  simp only [prodEns, tv_pd]
  exact (Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin e.size × Fin e'.size =>
    (e.prob ij.1 * e'.prob ij.2) •
    tens (pureDensity (e.vector ij.1)) (pureDensity (e'.vector ij.2)))).trans
    (Fintype.sum_prod_type _)

lemma prodEns_score (e : PureEnsemble (A × B)) (e' : PureEnsemble (A' × B')) :
    ∑ k, (prodEns e e').prob k * vnEntropy (traceRight (pureDensity ((prodEns e e').vector k))) =
      ∑ x, e.prob x * vnEntropy (traceRight (pureDensity (e.vector x))) +
      ∑ y, e'.prob y * vnEntropy (traceRight (pureDensity (e'.vector y))) := by
  simp only [prodEns, tv_pd, trR_tens]
  refine ((Equiv.sum_comp finProdFinEquiv.symm (fun ij : Fin e.size × Fin e'.size =>
    e.prob ij.1 * e'.prob ij.2 *
    vnEntropy (traceRight (pureDensity (e.vector ij.1)) ⊗ₖ
      traceRight (pureDensity (e'.vector ij.2))))).trans (Fintype.sum_prod_type _)).trans ?_
  simp only [X6KR.vn_kron (trR_dens _ (e.normalized _)) (trR_dens _ (e'.normalized _))]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, e'.total]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, e.total]; ring

theorem form_tens {ρ : Matrix (A × B) (A × B) ℂ} {σ : Matrix (A' × B') (A' × B') ℂ}
    (hρ : (scoreSet ρ).Nonempty) (hσ : (scoreSet σ).Nonempty) :
    formation (tens ρ σ) ≤ formation ρ + formation σ ∧ (scoreSet (tens ρ σ)).Nonempty := by
  have bdd : BddBelow (scoreSet (tens ρ σ)) := ⟨0, scoreSet_nonneg _⟩
  have key : ∀ r ∈ scoreSet ρ, ∀ r' ∈ scoreSet σ, formation (tens ρ σ) ≤ r + r' := by
    rintro r ⟨e, he, rfl⟩ r' ⟨e', he', rfl⟩
    rw [form_eq, ← prodEns_score]
    exact csInf_le bdd ⟨prodEns e e', by rw [prodEns_avg, he, he'], rfl⟩
  refine ⟨?_, ?_⟩
  · have h1 : ∀ r' ∈ scoreSet σ, formation (tens ρ σ) - r' ≤ formation ρ := fun r' hr' =>
      le_csInf hρ fun r hr => by linarith [key r hr r' hr']
    have h2 : formation (tens ρ σ) - formation ρ ≤ formation σ :=
      le_csInf hσ fun r' hr' => by linarith [h1 r' hr']
    linarith
  · obtain ⟨r, e, he, -⟩ := hρ
    obtain ⟨r', e', he', -⟩ := hσ
    exact ⟨_, prodEns e e', by rw [prodEns_avg, he, he'], rfl⟩

end X6RF


/-! X6: `C_ea ≤ log₂ d + C_χ` (single-use), via `S_e(ρ) ≥ Σ p S(Φ ψψ*)` for pure ensembles. -/

open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker Matrix ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace X6G16
open Matrix QAlgorithms Real
open QAlgorithms.Papers.Independent.Dependency50.P45 (entropyExchange inputMutualInfo
  maximalMutualInfo holevoCapacity)

/-- `S(ρ) ≤ log₂ |I|`. -/
lemma vn_le_log {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {ρ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) : vnEntropy ρ ≤ Real.logb 2 (Fintype.card I) := by
  have hH := hρ.1.1
  rw [X6CH.vn_eig' hH, Real.logb, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  set n : ℝ := (Fintype.card I : ℝ)
  have hn : 0 < n := by simp [n, Fintype.card_pos]
  have hs : ∑ i, hH.eigenvalues i = 1 := by
    have := congrArg Complex.re (hH.trace_eq_sum_eigenvalues)
    rw [hρ.2] at this
    simpa using this.symm
  have key : ∀ i, negMulLog (hH.eigenvalues i) - hH.eigenvalues i * Real.log n ≤
      n⁻¹ - hH.eigenvalues i := by
    intro i
    set t := hH.eigenvalues i
    have ht : 0 ≤ t := hρ.1.eigenvalues_nonneg i
    rcases ht.eq_or_lt with h | h
    · rw [← h]; simp [hn.le]
    · have hl := Real.one_sub_inv_le_log_of_pos (mul_pos hn h)
      rw [Real.negMulLog, Real.log_mul hn.ne' h.ne'] at *
      have : t * (1 - (n * t)⁻¹) = t - n⁻¹ := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl h.le]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have : (Fintype.card I : ℝ) * n⁻¹ = 1 := by simp [n, hn.ne']
  linarith

variable {d : ℕ}

lemma holevo_bdd (hd : 0 < d) (Phi : Superop (Fin d) (Fin d)) (hPhi : IsChannel Phi) :
    BddAbove {v | ∃ (m : ℕ) (q : Fin m → ℝ) (rho : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧ (∀ j, IsDensityMatrix (rho j)) ∧
      v = vnEntropy (Phi (∑ j, (q j : ℂ) • rho j)) - ∑ j, q j * vnEntropy (Phi (rho j))} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨Real.logb 2 (Fintype.card (Fin d)), ?_⟩
  rintro v ⟨m, q, rho, hq, hq1, hr, rfl⟩
  have havg : IsDensityMatrix (∑ j, (q j : ℂ) • rho j) := by
    refine ⟨Matrix.posSemidef_sum _ fun j _ => (hr j).1.smul (by exact_mod_cast hq j), ?_⟩
    rw [trace_sum]
    simp only [trace_smul, (hr _).2, smul_eq_mul, mul_one]
    exact_mod_cast hq1
  have h1 := vn_le_log (X6ZC.chan_dens Phi hPhi _ havg)
  have h2 : 0 ≤ ∑ j, q j * vnEntropy (Phi (rho j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (X6RF.vn_nonneg' (X6ZC.chan_dens Phi hPhi _ (hr j)))
  linarith

open QAlgorithms.Papers.Independent.Information100.P08 (PureEnsemble pureAverage) in
theorem ea_bound (hd : 0 < d) (Phi : Superop (Fin d) (Fin d)) (hPhi : IsChannel Phi) :
    maximalMutualInfo Phi ≤ Real.logb 2 d + holevoCapacity Phi := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpd : ∀ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 → IsDensityMatrix (pureDensity v) :=
    fun v hv => ⟨X6CH.pd_psd v, X6CH.pd_trace v hv⟩
  set v0 : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℂ)
  have hv0 : ‖v0‖ = 1 := by simp [v0]
  unfold maximalMutualInfo
  refine csSup_le ⟨_, _, hpd v0 hv0, rfl⟩ ?_
  rintro v ⟨ρ, hρ, rfl⟩
  obtain ⟨e, he⟩ := X6EF.ens_exists hρ
  have h1 := X6EX.pure_ensemble hd Phi hPhi e
  rw [he] at h1
  have h2 : vnEntropy (Phi ρ) - ∑ j, e.prob j * vnEntropy (Phi (pureDensity (e.vector j))) ≤
      holevoCapacity Phi := by
    refine le_csSup (holevo_bdd hd Phi hPhi) ⟨e.size, e.prob, fun j => pureDensity (e.vector j),
      e.nonneg, e.total, fun j => hpd _ (e.normalized j), ?_⟩
    rw [← he]
    simp [pureAverage, Complex.coe_smul]
  have h3 := vn_le_log hρ
  simp only [Fintype.card_fin] at h3
  unfold inputMutualInfo
  linarith

end X6G16


open scoped Matrix ComplexConjugate ComplexOrder

noncomputable section

section
open QAlgorithms QAlgorithms.Papers.Independent.Gap20.P16

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution
    {d : ℕ} (hd : 0 < d) (Phi : Superop (Fin d) (Fin d)) (hPhi : IsChannel Phi) :
    QAlgorithms.Papers.Independent.Dependency50.P45.maximalMutualInfo Phi ≤
      Real.logb 2 d + QAlgorithms.Papers.Independent.Dependency50.P45.holevoCapacity Phi := by
  convert X6G16.ea_bound hd Phi hPhi using 2
