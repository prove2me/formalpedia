-- Prove2me | solution 1 for HamSimOptLB.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:49:21.949975+00:00
-- url     : https://prove2.me/submissions/9f960467-3dca-463b-b003-02ab0f149fc0

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
import Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_22.hex_4b.Def_HamSimOptLB_GateInstances
import Theorems.hex_81.hex_81.Thm_HamSimOptLB_lemma_5

set_option autoImplicit false

open HamSimOptLB
open SparseHamSim
open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace L9

section Fid
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_herm (Δ : Matrix n n ℂ) (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  unfold traceNorm
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) with hD
  have hspec : Δ = U * D * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hsq : Δᴴ * Δ = U * (D * D) * star U := by
    rw [hΔ.eq]
    conv_lhs => rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDD : D * D = Matrix.diagonal (fun i => ((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    rw [hD, Matrix.diagonal_mul_diagonal]; congr 1; funext i; simp [sq]
  have hc : (Δᴴ * Δ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) := by
    rw [hsq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, hDD,
      Matrix.charpoly_diagonal]
  have h1 := (Matrix.isHermitian_conjTranspose_mul_self Δ).roots_charpoly_eq_eigenvalues
  have hne : ∀ i ∈ (Finset.univ : Finset n),
      (Polynomial.X - Polynomial.C (((hΔ.eigenvalues i ^ 2 : ℝ) : ℂ))) ≠ 0 :=
    fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hc, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)] at h1
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
  have h3 := congrArg (Multiset.map (fun z : ℂ => z.re)) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h3
  have h4 : Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val =
      Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val := by
    rw [h3]
    congr 1
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  have h5 : Multiset.map (fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i))
      Finset.univ.val = Multiset.map Real.sqrt
        (Multiset.map (fun i => (Matrix.isHermitian_conjTranspose_mul_self Δ).eigenvalues i) Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  have h6 : Multiset.map (fun i => |hΔ.eigenvalues i|) Finset.univ.val =
      Multiset.map Real.sqrt (Multiset.map (fun i => hΔ.eigenvalues i ^ 2) Finset.univ.val) := by
    rw [Multiset.map_map]; congr 1; funext i; simp [Function.comp_def, Real.sqrt_sq_eq_abs]
  rw [h5, h6, h4]

/-- Fidelity is controlled by the trace distance: `1 − ⟨ψ|σ|ψ⟩ ≤ ½‖ψψ† − σ‖₁`. -/
theorem fid_le (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (σ : Matrix n n ℂ) (hσH : σ.IsHermitian)
    (hσ1 : σ.trace = 1) :
    1 - ((Matrix.vecMulVec ψ (star ψ) * σ).trace).re ≤ traceDist (Matrix.vecMulVec ψ (star ψ)) σ := by
  set P := Matrix.vecMulVec ψ (star ψ) with hP
  have hPH : P.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star ψ).isHermitian
  set Δ := P - σ with hΔdef
  have hΔ : Δ.IsHermitian := hPH.sub hσH
  set U : Matrix n n ℂ := (hΔ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set lam := hΔ.eigenvalues with hlam
  have hspec : Δ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    have := hΔ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  -- Tr(P P) = 1
  have hPP : (P * P).trace = 1 := by
    have e : P * P = (star ψ ⬝ᵥ ψ) • P := by
      rw [hP, Matrix.vecMulVec_mul]
      have : star ψ ᵥ* Matrix.vecMulVec ψ (star ψ) = (star ψ ⬝ᵥ ψ) • star ψ := by
        ext j
        simp only [Matrix.vecMul, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      ext x y; simp [Matrix.vecMulVec, mul_left_comm]
    rw [e, hψ, one_smul, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  have hTrPΔ : (P * Δ).trace = 1 - (P * σ).trace := by
    rw [hΔdef, Matrix.mul_sub, Matrix.trace_sub, hPP]
  set w := star U *ᵥ ψ with hw
  have hsw : star ψ ᵥ* U = star w := by
    rw [hw, Matrix.star_mulVec]
    congr 1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hTr2 : (P * Δ).trace = ∑ i, ((lam i : ℝ) : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : (P * Δ).trace = (star U * P * U * Matrix.diagonal (RCLike.ofReal ∘ lam)).trace := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e1, hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, hsw]
    simp only [dotProduct, Matrix.vecMul_diagonal, Function.comp_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hw]
    have : star w i * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [show (RCLike.ofReal (lam i) : ℂ) = ((lam i : ℝ) : ℂ) from rfl, ← this]
    ring
  -- Σ ‖w i‖² = 1
  have hw1 : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h1 : star w ⬝ᵥ w = 1 := by
      rw [← hsw, ← Matrix.dotProduct_mulVec, hw, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hUU,
        Matrix.one_mulVec, hψ]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← h1]
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; rfl
  -- Σ λ = 0
  have hlam0 : ∑ i, lam i = 0 := by
    have h1 := hΔ.trace_eq_sum_eigenvalues
    have h2 : Δ.trace = 0 := by
      rw [hΔdef, Matrix.trace_sub, hσ1, hP, Matrix.trace_vecMulVec, dotProduct_comm, hψ, sub_self]
    rw [h2] at h1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, h1]
    rfl
  have htn := traceNorm_herm Δ hΔ
  have hre : (P * Δ).trace.re = ∑ i, lam i * ‖w i‖ ^ 2 := by
    rw [hTr2, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hfinal : ∑ i, lam i * ‖w i‖ ^ 2 ≤ (∑ i, |lam i|) / 2 := by
    have hp1 : ∀ i, ‖w i‖ ^ 2 ≤ 1 := by
      intro i
      rw [← hw1]
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hterm : ∀ i, lam i * ‖w i‖ ^ 2 ≤ (|lam i| + lam i) / 2 := by
      intro i
      have h0 := sq_nonneg (‖w i‖)
      rcases le_or_gt 0 (lam i) with h | h
      · rw [abs_of_nonneg h]; nlinarith [hp1 i]
      · rw [abs_of_neg h]; nlinarith
    calc ∑ i, lam i * ‖w i‖ ^ 2 ≤ ∑ i, (|lam i| + lam i) / 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, |lam i|) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hlam0, add_zero]
  unfold traceDist
  rw [← hΔdef, htn]
  have : 1 - (P * σ).trace.re = (P * Δ).trace.re := by rw [hTrPΔ]; simp
  rw [this, hre]
  exact hfinal

end Fid

end L9

namespace L9

section TP
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Tensor product of single-qubit matrices on the register `X`. -/
def tp2 (F : X → Matrix (Fin 2) (Fin 2) ℂ) : Op X := fun y x => ∏ i, F i (y i) (x i)

theorem tp2_mul (F G : X → Matrix (Fin 2) (Fin 2) ℂ) : tp2 F * tp2 G = tp2 (fun i => F i * G i) := by
  ext y x
  simp only [Matrix.mul_apply, tp2]
  rw [Fintype.prod_sum (fun i z => F i (y i) z * G i z (x i))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tp2_conjTranspose (F : X → Matrix (Fin 2) (Fin 2) ℂ) : (tp2 F)ᴴ = tp2 (fun i => (F i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, tp2, star_prod]

theorem tp2_diag (d : X → Fin 2 → ℂ) :
    tp2 (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun x => ∏ i, d i (x i)) := by
  ext y x
  simp only [tp2, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tp2_one : tp2 (fun _ : X => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  have := tp2_diag (X := X) (fun _ _ => (1 : ℂ))
  simp only [Matrix.diagonal_one, Finset.prod_const_one] at this
  exact this

end TP

section Diag
variable {X : Type} [Fintype X] [DecidableEq X]

theorem smul_diag (c : ℂ) (d : (X → Fin 2) → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun x => c * d x) := by
  rw [← Matrix.diagonal_smul]; rfl

theorem sum_diag {ι : Type} (s : Finset ι) (d : ι → (X → Fin 2) → ℂ) :
    ∑ i ∈ s, Matrix.diagonal (d i) = Matrix.diagonal (fun x => ∑ i ∈ s, d i x) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem evolve_diag (τ : ℝ) (d : (X → Fin 2) → ℂ) :
    evolve τ (Matrix.diagonal d) = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * τ) * d x)) := by
  unfold evolve
  rw [smul_diag, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

end Diag

section States
variable {L : ℕ}

/-- Single-qubit factor of `ψ_s = U_s |+^K 0^{L-K}⟩`. -/
noncomputable def phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (if b = 1 then Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) else 1)
  else (if b = 0 then 1 else 0)

/-- Single-qubit factor of the witness `|+^K 0^{L-K}⟩`. -/
noncomputable def phi0 (K : ℕ) (j : Fin L) : Fin 2 → ℂ := fun b =>
  if j.val < K then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else (if b = 0 then 1 else 0)

noncomputable def psiS (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : (Fin L → Fin 2) → ℂ :=
  fun x => ∏ j, phi K a j (s j) (x j)

noncomputable def psi0 (K : ℕ) : (Fin L → Fin 2) → ℂ := fun x => ∏ j, phi0 K j (x j)

noncomputable def rho0 (K : ℕ) : Op (Fin L) := Matrix.vecMulVec (psi0 (L := L) K) (star (psi0 K))

theorem sqrt2_inv_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem norm_phi (K : ℕ) (a : Fin L → ℝ) (j : Fin L) (σ : ℤˣ) :
    ∑ b, star (phi K a j σ b) * phi K a j σ b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi
  by_cases hj : j.val < K
  · simp only [if_pos hj, Fin.zero_eq_one_iff, Nat.succ_ne_self, if_false, if_true, mul_one, star_mul']
    have h1 := sqrt2_inv_sq
    have h2 : star (Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * ((((σ : ℤ) : ℝ) * a j : ℝ) : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have e : star ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) * ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹) = 1 / 2 := by
      rw [mul_comm]; exact h1
    have key : ∀ (u e : ℂ), star u * u = 1 / 2 → star e * e = 1 →
        star u * u + star u * star e * (u * e) = 1 := by
      intro u e hu he
      linear_combination (1 + star e * e) * hu + (1 / 2 : ℂ) * he
    exact key _ _ e h2
  · simp [if_neg hj]

theorem norm_phi0 (K : ℕ) (j : Fin L) : ∑ b, star (phi0 K j b) * phi0 K j b = 1 := by
  rw [Fin.sum_univ_two]
  unfold phi0
  by_cases hj : j.val < K
  · simp only [if_pos hj]
    have := sqrt2_inv_sq
    rw [mul_comm] at this
    rw [this]; norm_num
  · simp [if_neg hj]

theorem unit_of_prod (f : Fin L → Fin 2 → ℂ) (hf : ∀ j, ∑ b, star (f j b) * f j b = 1) :
    star (fun x : Fin L → Fin 2 => ∏ j, f j (x j)) ⬝ᵥ (fun x => ∏ j, f j (x j)) = 1 := by
  simp only [dotProduct, Pi.star_apply, star_prod]
  rw [show (∑ x : Fin L → Fin 2, (∏ j, star (f j (x j))) * ∏ j, f j (x j)) =
      ∑ x : Fin L → Fin 2, ∏ j, (star (f j (x j)) * f j (x j)) by
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.prod_mul_distrib]]
  rw [← Fintype.prod_sum (fun j b => star (f j b) * f j b)]
  exact Finset.prod_eq_one (fun j _ => hf j)

theorem psiS_unit (K : ℕ) (a : Fin L → ℝ) (s : Fin L → ℤˣ) : star (psiS K a s) ⬝ᵥ psiS K a s = 1 :=
  unit_of_prod (fun j => phi K a j (s j)) (fun j => norm_phi K a j (s j))

theorem psi0_unit (K : ℕ) : star (psi0 (L := L) K) ⬝ᵥ psi0 K = 1 :=
  unit_of_prod (fun j => phi0 K j) (fun j => norm_phi0 K j)

theorem rho0_density (K : ℕ) : IsDensity (rho0 (L := L) K) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold rho0
  rw [Matrix.trace_vecMulVec, dotProduct_comm, psi0_unit]

end States

end L9

namespace L7
open L9

section Embed
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def eS (S : Finset Y) : (Y → Fin 2) ≃ ((S → Fin 2) × ({q // q ∉ S} → Fin 2)) :=
  Equiv.piEquivPiSubtypeProd (fun q => q ∈ S) (fun _ => Fin 2)

theorem embedOp_eq (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOp S u = Matrix.reindex (eS S).symm (eS S).symm
      (Matrix.kroneckerMap (· * ·) u (1 : Matrix ({q // q ∉ S} → Fin 2) ({q // q ∉ S} → Fin 2) ℂ)) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.kroneckerMap_apply]
  unfold embedOp
  simp only [Matrix.of_apply]
  by_cases h : ∀ q, q ∉ S → x q = y q
  · rw [if_pos h]
    have : (eS S x).2 = (eS S y).2 := by funext q; exact h q.1 q.2
    rw [this, Matrix.one_apply_eq, mul_one]; rfl
  · rw [if_neg h]
    have : (eS S x).2 ≠ (eS S y).2 := by
      intro h'; apply h; intro q hq; exact congrFun h' ⟨q, hq⟩
    rw [Matrix.one_apply_ne this, mul_zero]

theorem embedOp_unitary (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (S → Fin 2) ℂ) : embedOp S u ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', embedOp_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [← Matrix.star_eq_conjTranspose, hu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem circuit_unitary (c : Circuit Y) : c.unitary ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ := by
  unfold Circuit.unitary
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.support g.u g.unitary

end Embed

end L7

namespace L7
open L9

section Embed1
variable {Y : Type} [Fintype Y] [DecidableEq Y]

def embed1 (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op Y :=
  Matrix.of fun x y => if (∀ r, r ≠ q → x r = y r) then M (x q) (y q) else 0

theorem sum_collapse (q : Y) (x : Y → Fin 2) (g : (Y → Fin 2) → ℂ)
    (hg : ∀ z, ¬ (∀ r, r ≠ q → x r = z r) → g z = 0) :
    ∑ z, g z = ∑ b : Fin 2, g (Function.update x q b) := by
  rw [Fin.sum_univ_two]
  apply Fintype.sum_eq_add
  · intro h
    have := congrFun h q
    simp at this
  · intro z ⟨h0, h1⟩
    apply hg
    intro hz
    have hz' : z = Function.update x q (z q) := by
      funext r
      by_cases hr : r = q
      · subst hr; simp
      · rw [Function.update_of_ne hr]; exact (hz r hr).symm
    rcases Fin.exists_fin_two.mp ⟨z q, rfl⟩ with h | h
    · exact h0 (by rw [hz', h])
    · exact h1 (by rw [hz', h])

theorem embed1_mul_apply (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Op Y) (x y : Y → Fin 2) :
    (embed1 q M * N) x y = ∑ b : Fin 2, M (x q) b * N (Function.update x q b) y := by
  rw [Matrix.mul_apply]
  rw [sum_collapse q x (fun z => embed1 q M x z * N z y)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg hz, zero_mul]

theorem mul_embed1_apply (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (N : Op Y) (x y : Y → Fin 2) :
    (N * embed1 q M) x y = ∑ b : Fin 2, N x (Function.update y q b) * M b (y q) := by
  rw [Matrix.mul_apply]
  rw [sum_collapse q y (fun z => N x z * embed1 q M z y)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg (fun h => hz (fun r hr => (h r hr).symm)), mul_zero]

theorem embed1_mulVec (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) (f : (Y → Fin 2) → ℂ) (x : Y → Fin 2) :
    (embed1 q M *ᵥ f) x = ∑ b : Fin 2, M (x q) b * f (Function.update x q b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_collapse q x (fun z => embed1 q M x z * f z)]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold embed1
    rw [Matrix.of_apply, if_pos (fun r hr => by rw [Function.update_of_ne hr]), Function.update_self]
  · intro z hz
    unfold embed1
    rw [Matrix.of_apply, if_neg hz, zero_mul]

theorem embed1_mul (q : Y) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 q M * embed1 q N = embed1 q (M * N) := by
  ext x y
  rw [embed1_mul_apply]
  unfold embed1
  simp only [Matrix.of_apply]
  by_cases h : ∀ r, r ≠ q → x r = y r
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [if_pos (fun r hr => by rw [Function.update_of_ne hr]; exact h r hr), Function.update_self]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg (fun h' => h (fun r hr => by have := h' r hr; rwa [Function.update_of_ne hr] at this)), mul_zero]

theorem embed1_one (q : Y) : embed1 q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  unfold embed1
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases h' : ∀ r, r ≠ q → x r = y r
    · rw [if_pos h']
      have : x q ≠ y q := by
        intro hq; apply h; funext r; by_cases hr : r = q
        · subst hr; exact hq
        · exact h' r hr
      rw [if_neg this]
    · rw [if_neg h']

theorem embed1_conjTranspose (q : Y) (M : Matrix (Fin 2) (Fin 2) ℂ) : (embed1 q M)ᴴ = embed1 q Mᴴ := by
  ext x y
  unfold embed1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ r, r ≠ q → x r = y r
  · rw [if_pos h, if_pos (fun r hr => (h r hr).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun r hr => (h' r hr).symm)), star_zero]

end Embed1

end L7

namespace L7
open L9

section Inv
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem embedOp_comm (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) (q : Y) (hq : q ∉ S)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : embedOp S u * embed1 q M = embed1 q M * embedOp S u := by
  ext x y
  rw [mul_embed1_apply, embed1_mul_apply]
  set C := ∀ r, r ∉ S → r ≠ q → x r = y r with hCdef
  have hsub1 : ∀ b : Fin 2, (fun r : S => Function.update y q b r) = (fun r : S => y r) := by
    intro b; funext r; rw [Function.update_of_ne (fun h => hq (by rw [← h]; exact r.2))]
  have hsub2 : ∀ b : Fin 2, (fun r : S => Function.update x q b r) = (fun r : S => x r) := by
    intro b; funext r; rw [Function.update_of_ne (fun h => hq (by rw [← h]; exact r.2))]
  have hc1 : ∀ b : Fin 2, (∀ r, r ∉ S → x r = Function.update y q b r) ↔ (x q = b ∧ C) := by
    intro b; constructor
    · intro h; refine ⟨by have := h q hq; simpa using this, fun r hr hrq => ?_⟩
      have := h r hr; rwa [Function.update_of_ne hrq] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrq : r = q
      · subst hrq; simp [h1]
      · rw [Function.update_of_ne hrq]; exact h2 r hr hrq
  have hc2 : ∀ b : Fin 2, (∀ r, r ∉ S → Function.update x q b r = y r) ↔ (b = y q ∧ C) := by
    intro b; constructor
    · intro h; refine ⟨by have := h q hq; simpa using this, fun r hr hrq => ?_⟩
      have := h r hr; rwa [Function.update_of_ne hrq] at this
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrq : r = q
      · subst hrq; simp [h1]
      · rw [Function.update_of_ne hrq]; exact h2 r hr hrq
  unfold embedOp
  simp only [Matrix.of_apply]
  have e1 : ∀ b : Fin 2, (if ∀ r, r ∉ S → x r = Function.update y q b r then
      u (fun r : S => x r) (fun r : S => Function.update y q b r) else 0) * M b (y q) =
      if b = x q then (if C then u (fun r : S => x r) (fun r : S => y r) * M (x q) (y q) else 0) else 0 := by
    intro b
    by_cases hb : b = x q
    · subst hb
      by_cases hC : C
      · rw [if_pos ((hc1 _).mpr ⟨rfl, hC⟩), if_pos rfl, if_pos hC, hsub1]
      · rw [if_neg (fun h => hC ((hc1 _).mp h).2), if_pos rfl, if_neg hC, zero_mul]
    · rw [if_neg (fun h => hb ((hc1 b).mp h).1.symm), if_neg hb, zero_mul]
  have e2 : ∀ b : Fin 2, M (x q) b * (if ∀ r, r ∉ S → Function.update x q b r = y r then
      u (fun r : S => Function.update x q b r) (fun r : S => y r) else 0) =
      if b = y q then (if C then u (fun r : S => x r) (fun r : S => y r) * M (x q) (y q) else 0) else 0 := by
    intro b
    by_cases hb : b = y q
    · subst hb
      by_cases hC : C
      · rw [if_pos ((hc2 _).mpr ⟨rfl, hC⟩), if_pos rfl, if_pos hC, hsub2, mul_comm]
      · rw [if_neg (fun h => hC ((hc2 _).mp h).2), if_pos rfl, if_neg hC, mul_zero]
    · rw [if_neg (fun h => hb ((hc2 b).mp h).1), if_neg hb, mul_zero]
  simp_rw [e1, e2]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]

/-- A single-qubit gate as an `embed1`. -/
def u1 (S : Finset Y) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun b b' => u (fun _ => b) (fun _ => b')

theorem embedOp_single (q : Y) (S : Finset Y) (hS : S = {q}) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ) :
    embedOp S u = embed1 q (u1 S u) := by
  subst hS
  ext x y
  unfold embedOp embed1 u1
  simp only [Matrix.of_apply, Finset.mem_singleton]
  have hx : (fun r : ({q} : Finset Y) => x r) = (fun _ => x q) := by
    funext r; rw [Finset.mem_singleton.mp r.2]
  have hy : (fun r : ({q} : Finset Y) => y r) = (fun _ => y q) := by
    funext r; rw [Finset.mem_singleton.mp r.2]
  rw [hx, hy]

def eq1 (q : Y) : Fin 2 ≃ (({q} : Finset Y) → Fin 2) where
  toFun b := fun _ => b
  invFun f := f ⟨q, Finset.mem_singleton_self q⟩
  left_inv b := rfl
  right_inv f := by
    funext r
    have : r = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.mp r.2)
    rw [this]

theorem u1_unitary (q : Y) (S : Finset Y) (hS : S = {q}) (u : Matrix (S → Fin 2) (S → Fin 2) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (S → Fin 2) ℂ) : u1 S u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  subst hS
  have : u1 ({q} : Finset Y) u = u.submatrix (eq1 q) (eq1 q) := rfl
  rw [this, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [hu]
  exact Matrix.submatrix_one_equiv _

/-- The invariant: every qubit of `U` carries a pure state uncorrelated with the rest. -/
def Inv (U : Finset Y) (v : (Y → Fin 2) → ℂ) : Prop :=
  ∀ q ∈ U, ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧ embed1 q (Matrix.vecMulVec φ (star φ)) *ᵥ v = v

theorem inv_gate (U : Finset Y) (g : Gate Y) (hg : ∀ q ∈ U, q ∉ g.support ∨ g.support = {q})
    (v : (Y → Fin 2) → ℂ) (hv : Inv U v) : Inv U (g.op *ᵥ v) := by
  intro q hq
  obtain ⟨φ, hφ1, hφ⟩ := hv q hq
  rcases hg q hq with h | h
  · refine ⟨φ, hφ1, ?_⟩
    unfold Gate.op
    rw [Matrix.mulVec_mulVec, ← embedOp_comm _ _ q h, ← Matrix.mulVec_mulVec, hφ]
  · set w := u1 g.support g.u with hw
    have hwu := u1_unitary q g.support h g.u g.unitary
    have hop : g.op = embed1 q w := embedOp_single q g.support h g.u
    refine ⟨w *ᵥ φ, ?_, ?_⟩
    · rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.mem_unitaryGroup_iff'] at hwu
      rw [← Matrix.star_eq_conjTranspose, hwu, Matrix.one_mulVec, hφ1]
    · rw [hop]
      have hP : Matrix.vecMulVec (w *ᵥ φ) (star (w *ᵥ φ)) = w * Matrix.vecMulVec φ (star φ) * wᴴ := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
      rw [hP, ← embed1_mul, ← embed1_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        embed1_mul q wᴴ w]
      rw [Matrix.mem_unitaryGroup_iff'] at hwu
      rw [← Matrix.star_eq_conjTranspose, hwu, embed1_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hφ]

theorem unitary_cons (g : Gate Y) (W : Circuit Y) : Circuit.unitary (g :: W) = Circuit.unitary W * g.op := by
  unfold Circuit.unitary
  simp [List.reverse_cons, List.prod_append]

theorem inv_circuit (U : Finset Y) (W : Circuit Y)
    (hW : ∀ g ∈ W, ∀ q ∈ U, q ∉ g.support ∨ g.support = {q}) :
    ∀ v, Inv U v → Inv U (W.unitary *ᵥ v) := by
  induction W with
  | nil => intro v hv; simpa [Circuit.unitary] using hv
  | cons g W ih =>
    intro v hv
    rw [unitary_cons, ← Matrix.mulVec_mulVec]
    exact ih (fun g' hg' => hW g' (List.mem_cons_of_mem g hg')) _
      (inv_gate U g (hW g List.mem_cons_self) v hv)

end Inv

end L7

namespace L7
open L9

section Out
variable {X : Type} [Fintype X] [DecidableEq X]

def extZ (m : ℕ) (f : (X → Fin 2) → ℂ) : ((X ⊕ Fin m) → Fin 2) → ℂ :=
  fun w => if (∀ i, w (Sum.inr i) = 0) then f (fun q => w (Sum.inl q)) else 0

theorem withZeroAncilla_pure (m : ℕ) (f : (X → Fin 2) → ℂ) :
    withZeroAncilla m (Matrix.vecMulVec f (star f)) = Matrix.vecMulVec (extZ m f) (star (extZ m f)) := by
  ext x y
  unfold withZeroAncilla extZ
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hx : ∀ i, x (Sum.inr i) = 0 <;> by_cases hy : ∀ i, y (Sum.inr i) = 0 <;> simp [hx, hy]

theorem dilation_pure (m : ℕ) (W : Circuit (X ⊕ Fin m)) (f : (X → Fin 2) → ℂ) :
    dilationChannel W (Matrix.vecMulVec f (star f)) =
      traceAncilla m (Matrix.vecMulVec (W.unitary *ᵥ extZ m f) (star (W.unitary *ᵥ extZ m f))) := by
  unfold dilationChannel
  rw [withZeroAncilla_pure, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- column of `v` at ancilla configuration `z`. -/
def col (m : ℕ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) (z : Fin m → Fin 2) : (X → Fin 2) → ℂ :=
  fun x => v (Sum.elim x z)

theorem fid_trace (m : ℕ) (ψ : (X → Fin 2) → ℂ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) :
    (Matrix.vecMulVec ψ (star ψ) * traceAncilla m (Matrix.vecMulVec v (star v))).trace.re =
      ∑ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  have h : ψ ⬝ᵥ (star ψ ᵥ* traceAncilla m (Matrix.vecMulVec v (star v))) =
      ∑ z, (star ψ ⬝ᵥ col m v z) * star (star ψ ⬝ᵥ col m v z) := by
    simp only [dotProduct, Matrix.vecMul, traceAncilla, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      col, star_sum, star_mul', star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    ring
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

theorem col_embed1 (m : ℕ) (v : ((X ⊕ Fin m) → Fin 2) → ℂ) (q : X) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hv : embed1 (Sum.inl q) P *ᵥ v = v) (z : Fin m → Fin 2) :
    embed1 q P *ᵥ col m v z = col m v z := by
  funext x
  rw [embed1_mulVec]
  have := congrFun hv (Sum.elim x z)
  rw [embed1_mulVec] at this
  unfold col
  rw [← this]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  congr 2
  funext w
  cases w with
  | inl r =>
    by_cases hr : r = q
    · subst hr; simp
    · simp [Function.update_of_ne hr, Function.update_of_ne (show (Sum.inl r : X ⊕ Fin m) ≠ Sum.inl q from
        fun h => hr (Sum.inl_injective h))]
  | inr i => simp

theorem transfer (q : X) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) (ψ c : (X → Fin 2) → ℂ)
    (hc : embed1 q P *ᵥ c = c) : star ψ ⬝ᵥ c = star (embed1 q P *ᵥ ψ) ⬝ᵥ c := by
  conv_lhs => rw [← hc]
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, embed1_conjTranspose, hP]

end Out

end L7

namespace L7
open L9

section Pairs
variable {L : ℕ}

def prodV (G : Fin L → Fin 2 → Fin 2 → ℂ) : (Fin L × Fin 2 → Fin 2) → ℂ :=
  fun x => ∏ j, G j (x (j, 0)) (x (j, 1))

def modG (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) (H : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  if k = 0 then fun c0 c1 => ∑ b, P c0 b * H b c1 else fun c0 c1 => ∑ b, P c1 b * H c0 b

theorem apply1 (G : Fin L → Fin 2 → Fin 2 → ℂ) (j₀ : Fin L) (k : Fin 2) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 (j₀, k) P *ᵥ prodV G = prodV (Function.update G j₀ (modG P k (G j₀))) := by
  funext x
  rw [embed1_mulVec]
  unfold prodV
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  rw [Function.update_self]
  have hrest : ∀ b : Fin 2, ∏ j ∈ Finset.univ, G j (Function.update x (j₀, k) b (j, 0))
      (Function.update x (j₀, k) b (j, 1)) =
      G j₀ (Function.update x (j₀, k) b (j₀, 0)) (Function.update x (j₀, k) b (j₀, 1)) *
        ∏ j ∈ Finset.univ.erase j₀, G j (x (j, 0)) (x (j, 1)) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j₀ := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne (fun h => hj' (congrArg Prod.fst h)),
      Function.update_of_ne (fun h => hj' (congrArg Prod.fst h))]
  have hrest2 : ∏ j ∈ Finset.univ.erase j₀, Function.update G j₀ (modG P k (G j₀)) j (x (j, 0)) (x (j, 1)) =
      ∏ j ∈ Finset.univ.erase j₀, G j (x (j, 0)) (x (j, 1)) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hrest, ← mul_assoc]
  rw [hrest2, ← Finset.sum_mul]
  congr 1
  unfold modG
  fin_cases k
  · simp only [Fin.zero_eta, if_true]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [Function.update_self]
  · simp only [Fin.mk_one, one_ne_zero, if_false]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [Function.update_self]

theorem normsq_prodV (G : Fin L → Fin 2 → Fin 2 → ℂ) :
    ∑ x, ‖prodV G x‖ ^ 2 = ∏ j, ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖G j c0 c1‖ ^ 2 := by
  unfold prodV
  simp_rw [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.sum_equiv (Equiv.curry (Fin L) (Fin 2) (Fin 2)).symm
    (fun y : Fin L → Fin 2 → Fin 2 => ∏ j, ‖G j (y j 0) (y j 1)‖ ^ 2)
    (fun x : Fin L × Fin 2 → Fin 2 => ∏ j, ‖G j (x (j, 0)) (x (j, 1))‖ ^ 2) (fun y => rfl)]
  rw [← Fintype.prod_sum (fun j (c : Fin 2 → Fin 2) => ‖G j (c 0) (c 1)‖ ^ 2)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← Fintype.sum_equiv (piFinTwoEquiv (fun _ => Fin 2)).symm (fun p : Fin 2 × Fin 2 => ‖G j p.1 p.2‖ ^ 2)
    (fun c : Fin 2 → Fin 2 => ‖G j (c 0) (c 1)‖ ^ 2) (fun p => by simp [piFinTwoEquiv])]
  rw [Fintype.sum_prod_type]

end Pairs

end L7

namespace L7
open L9

section TwoQ
variable {L : ℕ}

theorem conj_exp_neg_I' (x : ℝ) : star (Complex.exp (-(Complex.I * (x : ℂ)))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

noncomputable def Psi (a : ℝ) : Fin 2 → Fin 2 → ℂ :=
  fun b c => (1 / 2 : ℂ) * (if b = 1 ∧ c = 1 then Complex.exp (-(Complex.I * (a : ℂ))) else 1)

theorem norm_one_add_exp (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) :
    ‖1 + (starRingEnd ℂ) (Complex.exp (-(Complex.I * (a : ℂ))))‖ = 2 * Real.cos (a / 2) := by
  have he : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (a : ℂ)))) = Complex.exp (Complex.I * (a : ℂ)) := by
    have := conj_exp_neg_I' a; rw [Complex.star_def] at this; exact this
  rw [he]
  have hc : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : ‖1 + Complex.exp (Complex.I * (a : ℂ))‖ ^ 2 = (2 * Real.cos (a / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    have h2 := Real.cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at h2
    have h3 := Real.sin_sq_add_cos_sq a
    nlinarith [h2, h3]
  have h0 : 0 ≤ ‖1 + Complex.exp (Complex.I * (a : ℂ))‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖1 + Complex.exp (Complex.I * (a : ℂ))‖ - 2 * Real.cos (a / 2)),
    sq_nonneg (‖1 + Complex.exp (Complex.I * (a : ℂ))‖ + 2 * Real.cos (a / 2))]

theorem core2 (u w e : ℂ) (huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1) (he : ‖e‖ = 1) (t : ℝ)
    (ht : ‖1 + (starRingEnd ℂ) e‖ = t) :
    ‖(1 / 2 : ℂ) * (u + w)‖ ^ 2 + ‖(1 / 2 : ℂ) * (u + w * e)‖ ^ 2 ≤ (1 + t / 2) / 2 := by
  have h1 : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (u * (starRingEnd ℂ) w).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
  have h2 : ‖u + w * e‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (u * (starRingEnd ℂ) (w * e)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq e, he]; ring
  have h3 : (u * (starRingEnd ℂ) w).re + (u * (starRingEnd ℂ) (w * e)).re =
      (u * (starRingEnd ℂ) w * (1 + (starRingEnd ℂ) e)).re := by
    rw [map_mul, ← Complex.add_re]; ring_nf
  have h4 : (u * (starRingEnd ℂ) w * (1 + (starRingEnd ℂ) e)).re ≤ ‖u‖ * ‖w‖ * t := by
    refine le_trans (Complex.re_le_norm _) (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, ht]
  have h5 : 2 * (‖u‖ * ‖w‖) ≤ 1 := by nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have ht0 : 0 ≤ t := by rw [← ht]; exact norm_nonneg _
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h1, h2]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hh]
  nlinarith [mul_le_mul_of_nonneg_right h5 ht0]

theorem pair_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) (φ : Fin 2 → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (k : Fin 2) :
    ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖modG (Matrix.vecMulVec φ (star φ)) k (Psi a) c0 c1‖ ^ 2 ≤
      (1 + Real.cos (a / 2)) / 2 := by
  have hφ' : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1 := by
    have := congrArg Complex.re hφ
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.one_re] at this
    have e0 : (star (φ 0) * φ 0).re = ‖φ 0‖ ^ 2 := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    have e1 : (star (φ 1) * φ 1).re = ‖φ 1‖ ^ 2 := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    linarith
  set e := Complex.exp (-(Complex.I * (a : ℂ))) with hedef
  have he : ‖e‖ = 1 := by rw [hedef, Complex.norm_exp]; simp
  have ht := norm_one_add_exp a ha0 ha1
  rw [← hedef] at ht
  set u := (starRingEnd ℂ) (φ 0)
  set w := (starRingEnd ℂ) (φ 1)
  have huw : ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 := by simp only [u, w, Complex.norm_conj]; exact hφ'
  have hc := core2 u w e huw he _ ht
  have hval : (1 + 2 * Real.cos (a / 2) / 2) / 2 = (1 + Real.cos (a / 2)) / 2 := by ring
  rw [hval] at hc
  set α : Fin 2 → ℂ := fun c => (1 / 2 : ℂ) * (u + w * (if c = 1 then e else 1)) with hα
  have key : ∀ c0 c1 : Fin 2, modG (Matrix.vecMulVec φ (star φ)) k (Psi a) c0 c1 =
      φ (if k = 0 then c0 else c1) * α (if k = 0 then c1 else c0) := by
    intro c0 c1
    unfold modG Psi
    simp only [hα, u, w]
    fin_cases k <;> fin_cases c0 <;> fin_cases c1 <;>
      simp [Fin.sum_univ_two, Matrix.vecMulVec_apply, hedef] <;> ring
  simp_rw [key, norm_mul, mul_pow]
  have hφs : ∑ c : Fin 2, ‖φ c‖ ^ 2 = 1 := by rw [Fin.sum_univ_two]; exact hφ'
  have hαs : ∑ c : Fin 2, ‖α c‖ ^ 2 = ‖(1 / 2 : ℂ) * (u + w)‖ ^ 2 + ‖(1 / 2 : ℂ) * (u + w * e)‖ ^ 2 := by
    rw [Fin.sum_univ_two]; simp [hα]
  by_cases hk : k = 0
  · simp only [hk, if_true]
    rw [← Finset.sum_mul_sum, hφs, hαs, one_mul]; exact hc
  · simp only [hk, if_false]
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, hφs, hαs, one_mul]; exact hc

end TwoQ

end L7

namespace L7
open L9

section FidW
variable {L : ℕ}

noncomputable def inX (L : ℕ) : (Fin L × Fin 2 → Fin 2) → ℂ := fun _ => ((2 : ℂ) ^ L)⁻¹

theorem extZ_normsq {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) (f : (X → Fin 2) → ℂ) :
    ∑ w, ‖extZ m f w‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X (Fin m) (Fin 2)).symm
    (fun p : (X → Fin 2) × (Fin m → Fin 2) => ‖extZ m f (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (0 : Fin m → Fin 2)]
  · unfold extZ; simp
  · intro z _ hz
    unfold extZ
    have : ¬ ∀ i, (Sum.elim x z : X ⊕ Fin m → Fin 2) (Sum.inr i) = 0 := by
      intro h; apply hz; funext i; simpa using h i
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inX_normsq : ∑ x, ‖inX L x‖ ^ 2 = 1 := by
  unfold inX
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  rw [norm_inv, norm_pow, Complex.norm_ofNat]
  push_cast
  rw [inv_pow, ← pow_mul, pow_mul']
  field_simp

theorem normsq_unitary {Y : Type} [Fintype Y] [DecidableEq Y] (U : Op Y)
    (hU : U ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ) (f : (Y → Fin 2) → ℂ) :
    ∑ w, ‖(U *ᵥ f) w‖ ^ 2 = ∑ w, ‖f w‖ ^ 2 := by
  have h : star (U *ᵥ f) ⬝ᵥ (U *ᵥ f) = star f ⬝ᵥ f := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
  have hr := congrArg Complex.re h
  simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hr
  have e : ∀ g : (Y → Fin 2) → ℂ, ∀ w, (star (g w) * g w).re = ‖g w‖ ^ 2 := by
    intro g w; rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp only [e] at hr
  exact hr

theorem bessel {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) (ψ : (X → Fin 2) → ℂ)
    (v : ((X ⊕ Fin m) → Fin 2) → ℂ) :
    ∑ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ w, ‖v w‖ ^ 2 := by
  have hz : ∀ z, ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ ^ 2) * ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    intro z
    have h1 : ‖star ψ ⬝ᵥ col m v z‖ ≤ ∑ x, ‖ψ x‖ * ‖v (Sum.elim x z)‖ := by
      refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Pi.star_apply, norm_mul, norm_star]; rfl
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖ψ x‖) (fun x => ‖v (Sum.elim x z)‖)
    have h0 : 0 ≤ ‖star ψ ⬝ᵥ col m v z‖ := norm_nonneg _
    calc ‖star ψ ⬝ᵥ col m v z‖ ^ 2 ≤ (∑ x, ‖ψ x‖ * ‖v (Sum.elim x z)‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := h2
  have hsplit : ∑ w, ‖v w‖ ^ 2 = ∑ z, ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow X (Fin m) (Fin 2)).symm
      (fun p : (X → Fin 2) × (Fin m → Fin 2) => ‖v (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit, Finset.mul_sum]
  exact Finset.sum_le_sum (fun z _ => hz z)

end FidW

end L7

namespace L7
open L9

section FidW2
variable {L : ℕ}

theorem vmv_herm (φ : Fin 2 → ℂ) : (Matrix.vecMulVec φ (star φ))ᴴ = Matrix.vecMulVec φ (star φ) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

theorem transfer_D (m : ℕ) (v : ((Fin L × Fin 2 ⊕ Fin m) → Fin 2) → ℂ) (k : Fin L → Fin 2)
    (φ : Fin L → Fin 2 → ℂ) (G : Fin L → Fin 2 → Fin 2 → ℂ) (z : Fin m → Fin 2) :
    ∀ D : Finset (Fin L), (∀ j ∈ D, embed1 (Sum.inl (j, k j)) (Matrix.vecMulVec (φ j) (star (φ j))) *ᵥ v = v) →
      star (prodV G) ⬝ᵥ col m v z = star (prodV (fun j => if j ∈ D then
        modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (G j) else G j)) ⬝ᵥ col m v z := by
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert j D hj ih =>
    intro hv
    rw [ih (fun i hi => hv i (Finset.mem_insert_of_mem hi))]
    have hc := col_embed1 m v (j, k j) _ (hv j (Finset.mem_insert_self j D)) z
    rw [transfer (j, k j) _ (vmv_herm (φ j)) _ _ hc, apply1]
    have hG : Function.update (fun i => if i ∈ D then modG (Matrix.vecMulVec (φ i) (star (φ i))) (k i) (G i) else G i) j
        (modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j)
          (if j ∈ D then modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (G j) else G j)) =
        (fun i => if i ∈ insert j D then modG (Matrix.vecMulVec (φ i) (star (φ i))) (k i) (G i) else G i) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [hj]
      · rw [Function.update_of_ne hij]; simp [hij]
    rw [hG]

theorem init_inv (m : ℕ) (U : Finset (Fin L × Fin 2 ⊕ Fin m)) (hU : ∀ q ∈ U, ∃ x0, q = Sum.inl x0) :
    Inv U (extZ m (inX L)) := by
  intro q hq
  obtain ⟨x0, rfl⟩ := hU q hq
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hr
  have hrr : r * star r = 1 / 2 := sqrt2_inv_sq
  refine ⟨fun _ => r, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    rw [mul_comm (star r) r, hrr]; norm_num
  · funext w
    rw [embed1_mulVec]
    have hf : ∀ b : Fin 2, extZ m (inX L) (Function.update w (Sum.inl x0) b) = extZ m (inX L) w := by
      intro b
      unfold extZ inX
      have : (∀ i, Function.update w (Sum.inl x0) b (Sum.inr i) = 0) ↔ (∀ i, w (Sum.inr i) = 0) := by
        constructor
        · intro h i; have := h i; rwa [Function.update_of_ne (by simp)] at this
        · intro h i; rw [Function.update_of_ne (by simp)]; exact h i
      simp only [this]
    simp only [hf, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Fin.sum_univ_two, ← add_mul, hrr]
    ring

noncomputable def psiP (a : Fin L → ℝ) : (Fin L × Fin 2 → Fin 2) → ℂ := prodV (fun j => Psi (a j))

theorem Psi_normsq (a : ℝ) : ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖Psi a c0 c1‖ ^ 2 = 1 := by
  unfold Psi
  simp [Fin.sum_univ_two, norm_mul, Complex.norm_exp]
  norm_num

theorem fid_circuit (a : Fin L → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ Real.pi) (m : ℕ)
    (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) (D : Finset (Fin L)) (k : Fin L → Fin 2)
    (hW : ∀ g ∈ W, ∀ j ∈ D, Sum.inl (j, k j) ∉ g.support ∨ g.support = {Sum.inl (j, k j)}) :
    (Matrix.vecMulVec (psiP a) (star (psiP a)) *
      dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).trace.re ≤
        ∏ j ∈ D, (1 + Real.cos (a j / 2)) / 2 := by
  rw [dilation_pure, fid_trace]
  set v := W.unitary *ᵥ extZ m (inX L) with hvdef
  set U : Finset (Fin L × Fin 2 ⊕ Fin m) := D.image (fun j => Sum.inl (j, k j)) with hUdef
  have hinv : Inv U v := by
    apply inv_circuit U W
    · intro g hg q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hW g hg j hj
    · apply init_inv m U
      intro q hq
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨_, rfl⟩
  have hφ : ∀ j, j ∈ D → ∃ φ : Fin 2 → ℂ, star φ ⬝ᵥ φ = 1 ∧
      embed1 (Sum.inl (j, k j)) (Matrix.vecMulVec φ (star φ)) *ᵥ v = v := fun j hj =>
    hinv _ (Finset.mem_image_of_mem _ hj)
  choose! φ hφ1 hφ2 using hφ
  have htr : ∀ z, star (psiP a) ⬝ᵥ col m v z = star (prodV (fun j => if j ∈ D then
      modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (Psi (a j)) else Psi (a j))) ⬝ᵥ col m v z :=
    fun z => transfer_D m v k φ (fun j => Psi (a j)) z D hφ2
  simp_rw [htr]
  refine le_trans (bessel m _ v) ?_
  have hv1 : ∑ w, ‖v w‖ ^ 2 = 1 := by
    rw [hvdef, normsq_unitary _ (circuit_unitary W), extZ_normsq, inX_normsq]
  rw [hv1, mul_one, normsq_prodV]
  have hle : ∀ j, ∑ c0 : Fin 2, ∑ c1 : Fin 2, ‖(if j ∈ D then
      modG (Matrix.vecMulVec (φ j) (star (φ j))) (k j) (Psi (a j)) else Psi (a j)) c0 c1‖ ^ 2 ≤
      (if j ∈ D then (1 + Real.cos (a j / 2)) / 2 else 1) := by
    intro j
    by_cases hj : j ∈ D
    · simp only [hj, if_true]
      exact pair_bound (a j) (ha j).1 (ha j).2 (φ j) (hφ1 j hj) (k j)
    · simp only [hj, if_false]
      exact le_of_eq (Psi_normsq (a j))
  refine le_trans (Finset.prod_le_prod (fun j _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (fun j _ => hle j)) (le_of_eq ?_)
  rw [Finset.prod_ite_mem, Finset.univ_inter]

end FidW2

end L7

namespace L7
open L9

section Final1
variable {L : ℕ}

theorem pow_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    (1 - x) ^ d ≤ 1 - min 1 (d * x) / 2 := by
  have h1 : 1 + d * x ≤ (1 + x) ^ d := one_add_mul_le_pow (by linarith) d
  have h2 : (1 - x) ^ d * (1 + x) ^ d ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  have hy : 0 ≤ (d : ℝ) * x := by positivity
  have h4 : (1 - x) ^ d * (1 + d * x) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h1 h3) h2
  rcases le_or_gt ((d : ℝ) * x) 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h.le]
    nlinarith

theorem x_lower (a0 : ℝ) (h0 : 0 ≤ a0) (h1 : a0 ≤ Real.pi / 2) :
    a0 ^ 2 / Real.pi ^ 2 ≤ (1 - Real.cos a0) / 2 := by
  have hcos : Real.cos a0 = 1 - 2 * Real.sin (a0 / 2) ^ 2 := by
    have h := Real.cos_two_mul (a0 / 2)
    rw [show 2 * (a0 / 2) = a0 by ring] at h
    rw [h]
    have := Real.sin_sq_add_cos_sq (a0 / 2)
    linarith
  rw [hcos]
  have hj := Real.mul_le_sin (x := a0 / 2) (by linarith) (by linarith [Real.pi_pos])
  have hpi := Real.pi_pos
  have hl : a0 / Real.pi ≤ Real.sin (a0 / 2) := by
    have : 2 / Real.pi * (a0 / 2) = a0 / Real.pi := by field_simp
    linarith
  have hl0 : 0 ≤ a0 / Real.pi := by positivity
  have hsq : (a0 / Real.pi) ^ 2 ≤ Real.sin (a0 / 2) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  rw [div_pow] at hsq
  linarith

theorem ratio_bound (a0 lam ϵ : ℝ) (ha0 : 0 < a0) (hlam : 0 ≤ lam) (hϵ : 0 < ϵ)
    (h : ϵ ≤ a0 ^ 2 + 2 * a0 * lam) : ϵ / a0 ^ 2 ≤ 2 + 16 * lam ^ 2 / ϵ := by
  have ha2 : 0 < a0 ^ 2 := by positivity
  have key : ϵ ^ 2 ≤ 2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2 := by
    rcases le_or_gt ϵ (2 * a0 ^ 2) with h1 | h1
    · nlinarith [sq_nonneg (lam * a0)]
    · have h2 : ϵ < 4 * a0 * lam := by nlinarith
      have h3 : ϵ * ϵ < (4 * a0 * lam) * (4 * a0 * lam) := mul_self_lt_mul_self hϵ.le h2
      nlinarith
  rw [div_le_iff₀ ha2]
  have e : (2 + 16 * lam ^ 2 / ϵ) * a0 ^ 2 = (2 * ϵ * a0 ^ 2 + 16 * lam ^ 2 * a0 ^ 2) / ϵ := by
    field_simp
  rw [e, le_div_iff₀ hϵ]
  nlinarith

theorem U2q_inX (a : Fin L → ℝ) : U2q a *ᵥ inX L = psiP a := by
  have hd : U2q a = Matrix.diagonal (fun x => Complex.exp (-(Complex.I * ((1 : ℝ) : ℂ)) *
      ∑ j, ((a j : ℝ) : ℂ) * (if x (j, 0) = 1 ∧ x (j, 1) = 1 then 1 else 0))) := by
    unfold U2q H2q
    have : ∀ j : Fin L, proj11 j = Matrix.diagonal (fun x : Fin L × Fin 2 → Fin 2 =>
        if x (j, 0) = 1 ∧ x (j, 1) = 1 then (1 : ℂ) else 0) := fun j => rfl
    simp_rw [this, smul_diag]
    rw [sum_diag, evolve_diag]
  ext x
  rw [hd, Matrix.mulVec_diagonal]
  unfold psiP prodV Psi inX
  rw [Finset.mul_sum, Complex.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_comm]
  congr 1
  · rw [one_div, inv_pow]
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    split_ifs
    · congr 1; push_cast; ring
    · simp

/-- Qubits touched by two-qubit gates. -/
def touched {Y : Type} [Fintype Y] [DecidableEq Y] : List (Gate Y) → Finset Y
  | [] => ∅
  | g :: W => (if g.support.card = 2 then g.support else ∅) ∪ touched W

theorem touched_card {Y : Type} [Fintype Y] [DecidableEq Y] (W : List (Gate Y)) :
    (touched W).card ≤ 2 * Circuit.twoQubitCount W := by
  induction W with
  | nil => simp [touched]
  | cons g W ih =>
    unfold touched Circuit.twoQubitCount
    rw [List.countP_cons]
    refine le_trans (Finset.card_union_le _ _) ?_
    unfold Circuit.twoQubitCount at ih
    by_cases h : g.support.card = 2
    · rw [if_pos h, h]; simp only [h, decide_true, if_true]; omega
    · rw [if_neg h, Finset.card_empty]; simp only [h, decide_false]; simp; omega

theorem untouched_good {Y : Type} [Fintype Y] [DecidableEq Y] (W : List (Gate Y)) (q : Y)
    (hq : q ∉ touched W) : ∀ g ∈ W, q ∉ g.support ∨ g.support = {q} := by
  induction W with
  | nil => intro g hg; simp at hg
  | cons g' W ih =>
    intro g hg
    unfold touched at hq
    rw [Finset.mem_union, not_or] at hq
    rcases List.mem_cons.mp hg with h | h
    · subst h
      by_cases hs : q ∈ g.support
      · right
        have hc : g.support.card ≠ 2 := by
          intro hc; apply hq.1; rw [if_pos hc]; exact hs
        have h1 : g.support.card = 1 := by have := g.one_le_card; have := g.card_le_two; omega
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
        rw [hb] at hs ⊢
        rw [Finset.mem_singleton.mp hs]
      · left; exact hs
    · exact ih hq.2 g h

end Final1

end L7

namespace L7
open L9

section Final2
variable {L : ℕ}

theorem head_card (K : ℕ) (hK : K ≤ L) : (Finset.univ.filter (fun j : Fin L => j.val < K)).card = K := by
  have : (Finset.univ.filter (fun j : Fin L => j.val < K)).map Fin.valEmbedding = Finset.range K := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

theorem exists_D (K : ℕ) (hKL : K ≤ L) (m : ℕ) (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) (G : ℕ)
    (hG : W.twoQubitCount ≤ G) :
    ∃ D : Finset (Fin L), ∃ k : Fin L → Fin 2, (∀ j ∈ D, j.val < K) ∧ K ≤ D.card + G ∧
      (∀ g ∈ W, ∀ j ∈ D, Sum.inl (j, k j) ∉ g.support ∨ g.support = {Sum.inl (j, k j)}) := by
  set T := touched W with hT
  set D := Finset.univ.filter (fun j : Fin L => j.val < K ∧
    ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)) with hD
  set k : Fin L → Fin 2 := fun j => if (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T then 0 else 1 with hk
  set C := Finset.univ.filter (fun j : Fin L => j.val < K ∧
    ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∈ T ∧ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∈ T)) with hC
  refine ⟨D, k, fun j hj => (Finset.mem_filter.mp hj).2.1, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin L => j.val < K))
      (fun j => (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)
    rw [head_card K hKL, Finset.filter_filter, Finset.filter_filter] at hsplit
    have hCeq : Finset.univ.filter (fun j : Fin L => j.val < K ∧
        ¬ ((Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T ∨ (Sum.inl (j, 1) : Fin L × Fin 2 ⊕ Fin m) ∉ T)) = C := by
      rw [hC]; congr 1; funext j; simp only [not_or, not_not]
    rw [hCeq, ← hD] at hsplit
    have h2C : 2 * C.card ≤ T.card := by
      have : (C ×ˢ (Finset.univ : Finset (Fin 2))).card ≤ T.card := by
        apply Finset.card_le_card_of_injOn (fun p => (Sum.inl (p.1, p.2) : Fin L × Fin 2 ⊕ Fin m))
        · intro p hp
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hC, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe]
          rcases Fin.exists_fin_two.mp ⟨p.2, rfl⟩ with h | h
          · rw [h]; exact hp.1.2.1
          · rw [h]; exact hp.1.2.2
        · intro p _ q _ hpq
          simp only [Sum.inl.injEq, Prod.mk.injEq] at hpq
          exact Prod.ext hpq.1 hpq.2
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at this
      linarith
    have hTc := touched_card W
    rw [← hT] at hTc
    omega
  · intro g hg j hj
    have hj' := (Finset.mem_filter.mp hj).2.2
    have hnot : (Sum.inl (j, k j) : Fin L × Fin 2 ⊕ Fin m) ∉ T := by
      simp only [hk]
      by_cases h0 : (Sum.inl (j, 0) : Fin L × Fin 2 ⊕ Fin m) ∉ T
      · rw [if_pos h0]; exact h0
      · rw [if_neg h0]; rcases hj' with h | h
        · exact absurd h h0
        · exact h
    exact untouched_good W _ hnot g hg

theorem dil_props (m : ℕ) (W : Circuit (Fin L × Fin 2 ⊕ Fin m)) :
    (dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).PosSemidef ∧
      (dilationChannel W (Matrix.vecMulVec (inX L) (star (inX L)))).trace = 1 := by
  rw [dilation_pure]
  set v := W.unitary *ᵥ extZ m (inX L) with hvdef
  have hsum : traceAncilla m (Matrix.vecMulVec v (star v)) =
      ∑ z, Matrix.vecMulVec (col m v z) (star (col m v z)) := by
    ext x y
    simp [traceAncilla, Matrix.sum_apply, Matrix.vecMulVec_apply, col]
  rw [hsum]
  refine ⟨Matrix.posSemidef_sum _ (fun z _ => Matrix.posSemidef_vecMulVec_self_star _), ?_⟩
  rw [Matrix.trace_sum]
  have hv1 : ∑ w, ‖v w‖ ^ 2 = 1 := by
    rw [hvdef, normsq_unitary _ (circuit_unitary W), extZ_normsq, inX_normsq]
  have hsplit : ∑ w, ‖v w‖ ^ 2 = ∑ z, ∑ x, ‖v (Sum.elim x z)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin L × Fin 2) (Fin m) (Fin 2)).symm
      (fun p : (Fin L × Fin 2 → Fin 2) × (Fin m → Fin 2) => ‖v (Sum.elim p.1 p.2)‖ ^ 2) _ (fun p => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ z, (Matrix.vecMulVec (col m v z) (star (col m v z))).trace = ((∑ x, ‖v (Sum.elim x z)‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Matrix.trace_vecMulVec]
    simp only [dotProduct, col, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [this]
  rw [← Complex.ofReal_sum, ← hsplit, hv1, Complex.ofReal_one]

end Final2

end L7

theorem solution :
    ∃ ϵ₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∀ (G : ℕ) (E : Op (Fin L × Fin 2) → Op (Fin L × Fin 2)), IsGateChannel G E →
      (∀ ρ : Op (Fin L × Fin 2), IsDensity ρ → traceDist (conjBy (U2q a) ρ) (E ρ) ≤ ϵ) →
      ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      C₂ * (Kstar : ℝ) - C₃ * tailMass a Kstar ^ 2 / ϵ ≤ (G : ℝ) + C₁ := by
  refine ⟨1 / 4, by norm_num, 160, by norm_num, 1, by norm_num, 1280, by norm_num, ?_⟩
  intro L a ha ϵ hϵ hϵ0 G E hE happ K hK
  obtain ⟨nk, p, m, W, hp0, hp1, hW, hEq⟩ := hE
  have hKL : K ≤ L := hK.1
  have hlam0 : 0 ≤ tailMass a K := Finset.sum_nonneg (fun i _ => (ha.2.1 i).le)
  have ht : 0 ≤ tailMass a K ^ 2 / ϵ := by positivity
  have e1280 : (1280 : ℝ) * tailMass a K ^ 2 / ϵ = 1280 * (tailMass a K ^ 2 / ϵ) := by ring
  rw [e1280]
  by_cases hKG : K ≤ G
  · have : (K : ℝ) ≤ G := by exact_mod_cast hKG
    nlinarith
  push Not at hKG
  set i0 : Fin L := ⟨K - 1, by omega⟩ with hi0def
  have hi0 : i0.val + 1 = K := by simp only [hi0def]; omega
  set x := (1 - Real.cos (a i0 / 2)) / 2 with hx
  have ha0 := ha.2.1 i0
  have hab : ∀ j, 0 ≤ a j ∧ a j ≤ Real.pi := fun j => ⟨(ha.2.1 j).le, by linarith [ha.2.2 j, Real.pi_pos]⟩
  -- the witness
  set ρin := Matrix.vecMulVec (L7.inX L) (star (L7.inX L)) with hρdef
  have hin1 : star (L7.inX L) ⬝ᵥ L7.inX L = 1 := by
    have h := L7.inX_normsq (L := L)
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (L7.inX L x) * L7.inX L x = ((‖L7.inX L x‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [Complex.star_def, Complex.conj_mul']; norm_cast
    simp_rw [this]
    rw [← Complex.ofReal_sum, h, Complex.ofReal_one]
  have hρ : IsDensity ρin := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
    rw [hρdef, Matrix.trace_vecMulVec, dotProduct_comm, hin1]
  have h1 := happ ρin hρ
  have hc : conjBy (U2q a) ρin = Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) := by
    unfold conjBy
    rw [hρdef, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, L7.U2q_inX]
  rw [hc] at h1
  have hψ : star (L7.psiP a) ⬝ᵥ L7.psiP a = 1 := by
    have h := L7.normsq_prodV (fun j => L7.Psi (a j))
    simp_rw [L7.Psi_normsq, Finset.prod_const_one] at h
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (L7.psiP a x) * L7.psiP a x = ((‖L7.psiP a x‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [Complex.star_def, Complex.conj_mul']; norm_cast
    simp_rw [this]
    rw [← Complex.ofReal_sum]
    unfold L7.psiP
    rw [h, Complex.ofReal_one]
  -- output properties
  have hEρ : E ρin = ∑ r, ((p r : ℝ) : ℂ) • dilationChannel (W r) ρin := hEq ρin
  have hpsd : ∀ r, (((p r : ℝ) : ℂ) • dilationChannel (W r) ρin).PosSemidef := by
    intro r
    have := (L7.dil_props (m r) (W r)).1
    have hp : (0 : ℂ) ≤ ((p r : ℝ) : ℂ) := by exact_mod_cast hp0 r
    exact this.smul hp
  have hHerm : (E ρin).IsHermitian := by
    rw [hEρ]; exact (Matrix.posSemidef_sum _ (fun r _ => hpsd r)).isHermitian
  have htr1 : (E ρin).trace = 1 := by
    rw [hEρ, Matrix.trace_sum]
    have : ∀ r, (((p r : ℝ) : ℂ) • dilationChannel (W r) ρin).trace = ((p r : ℝ) : ℂ) := by
      intro r; rw [Matrix.trace_smul, (L7.dil_props (m r) (W r)).2, smul_eq_mul, mul_one]
    simp_rw [this]
    rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have hfid := L9.fid_le (L7.psiP a) hψ (E ρin) hHerm htr1
  -- per-circuit bound
  have hx0 : 0 ≤ x := by rw [hx]; linarith [Real.cos_le_one (a i0 / 2)]
  have hx1 : x ≤ 1 := by rw [hx]; linarith [Real.neg_one_le_cos (a i0 / 2)]
  have hper : ∀ r, (Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) * dilationChannel (W r) ρin).trace.re ≤
      (1 - x) ^ (K - G) := by
    intro r
    obtain ⟨D, k, hDK, hDc, hDg⟩ := L7.exists_D K hKL (m r) (W r) G (hW r)
    have h := L7.fid_circuit a hab (m r) (W r) D k hDg
    refine le_trans h ?_
    have hc1 : ∀ j ∈ D, (1 + Real.cos (a j / 2)) / 2 ≤ 1 - x := by
      intro j hj
      have hle : a i0 ≤ a j := ha.1 (show j ≤ i0 by rw [Fin.le_iff_val_le_val]; have := hDK j hj; omega)
      have hcos : Real.cos (a j / 2) ≤ Real.cos (a i0 / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [ha.2.2 j, Real.pi_pos]) (by linarith)
      rw [hx]; linarith
    have hc0 : ∀ j ∈ D, 0 ≤ (1 + Real.cos (a j / 2)) / 2 := fun j _ => by
      linarith [Real.neg_one_le_cos (a j / 2)]
    calc ∏ j ∈ D, (1 + Real.cos (a j / 2)) / 2 ≤ ∏ j ∈ D, (1 - x) := Finset.prod_le_prod hc0 hc1
      _ = (1 - x) ^ D.card := Finset.prod_const _
      _ ≤ (1 - x) ^ (K - G) := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hsum : (Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) * E ρin).trace.re ≤ (1 - x) ^ (K - G) := by
    rw [hEρ, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have : ∀ r, (Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) * (((p r : ℝ) : ℂ) • dilationChannel (W r) ρin)).trace.re =
        p r * (Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) * dilationChannel (W r) ρin).trace.re := by
      intro r; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [this]
    calc ∑ r, p r * (Matrix.vecMulVec (L7.psiP a) (star (L7.psiP a)) * dilationChannel (W r) ρin).trace.re
        ≤ ∑ r, p r * (1 - x) ^ (K - G) := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hper r) (hp0 r))
      _ = (1 - x) ^ (K - G) := by rw [← Finset.sum_mul, hp1, one_mul]
  have hpow := L7.pow_bound x hx0 hx1 (K - G)
  have hmin : min 1 (((K - G : ℕ) : ℝ) * x) ≤ 2 * ϵ := by linarith
  have hdx : ((K - G : ℕ) : ℝ) * x ≤ 2 * ϵ := by
    rcases le_total 1 (((K - G : ℕ) : ℝ) * x) with h | h
    · rw [min_eq_left h] at hmin; linarith
    · rw [min_eq_right h] at hmin; exact hmin
  have hcast : ((K - G : ℕ) : ℝ) = (K : ℝ) - G := by rw [Nat.cast_sub hKG.le]
  rw [hcast] at hdx
  have hxl := L7.x_lower (a i0 / 2) (by linarith) (by linarith [ha.2.2 i0])
  have h8 := (HamSimOptLB.lemma_5 L a ha.1 ha.2.1 ϵ hϵ K hK).2 i0 hi0
  have h9 := L7.ratio_bound (a i0) (tailMass a K) ϵ ha0 hlam0 hϵ h8
  have hpi := Real.pi_pos
  have hpi10 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hKG' : (0 : ℝ) < (K : ℝ) - G := by
    have : (G : ℝ) < K := by exact_mod_cast hKG
    linarith
  -- (K - G) * a0²/(4π²) ≤ 2ϵ
  have hA : ((K : ℝ) - G) * (a i0 ^ 2 / (4 * Real.pi ^ 2)) ≤ 2 * ϵ := by
    have : a i0 ^ 2 / (4 * Real.pi ^ 2) = (a i0 / 2) ^ 2 / Real.pi ^ 2 := by ring
    rw [this]
    calc ((K : ℝ) - G) * ((a i0 / 2) ^ 2 / Real.pi ^ 2) ≤ ((K : ℝ) - G) * x :=
          mul_le_mul_of_nonneg_left hxl hKG'.le
      _ ≤ 2 * ϵ := hdx
  have ha2 : 0 < a i0 ^ 2 := by positivity
  have hB : (K : ℝ) - G ≤ 8 * Real.pi ^ 2 * (ϵ / a i0 ^ 2) := by
    have e : ((K : ℝ) - G) * (a i0 ^ 2 / (4 * Real.pi ^ 2)) = ((K : ℝ) - G) * a i0 ^ 2 / (4 * Real.pi ^ 2) := by ring
    rw [e, div_le_iff₀ (by positivity)] at hA
    rw [mul_div_assoc', le_div_iff₀ ha2]
    nlinarith
  have e16 : 16 * tailMass a K ^ 2 / ϵ = 16 * (tailMass a K ^ 2 / ϵ) := by ring
  rw [e16] at h9
  have hC : 8 * Real.pi ^ 2 * (ϵ / a i0 ^ 2) ≤ 8 * Real.pi ^ 2 * (2 + 16 * (tailMass a K ^ 2 / ϵ)) :=
    mul_le_mul_of_nonneg_left h9 (by positivity)
  have hD : 8 * Real.pi ^ 2 * (2 + 16 * (tailMass a K ^ 2 / ϵ)) ≤ 160 + 1280 * (tailMass a K ^ 2 / ϵ) := by
    nlinarith
  linarith
