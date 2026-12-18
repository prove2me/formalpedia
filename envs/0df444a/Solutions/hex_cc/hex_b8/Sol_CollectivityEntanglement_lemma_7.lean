-- Prove2me | solution 1 for CollectivityEntanglement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:52:42.259813+00:00
-- url     : https://prove2.me/submissions/d770be86-5b6e-4868-917a-e50ec442b200

import Mathlib
import Definitions.hex_be.hex_23.Def_CollectivityEntanglement_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

open CollectivityEntanglement
open Classical

namespace A4CL6

noncomputable def nsq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma nsq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma nsq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    nsq (c • x) = Complex.normSq c * nsq x := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]


noncomputable def cip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma cip_self {ι : Type*} [Fintype ι] (x : ι → ℂ) : cip x x = (nsq x : ℂ) := by
  unfold cip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cip_mulVec {ι : Type*} [Fintype ι] (x : ι → ℂ) (M : Matrix ι ι ℂ) (y : ι → ℂ) :
    cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma cip_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip (c • x) y = star c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma cip_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    cip x (c • y) = c * cip x y := by
  unfold cip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma cip_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℂ) :
    cip x (y - z) = cip x y - cip x z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma cip_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) : cip y x = star (cip x y) := by
  unfold cip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma norm_cip_le {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    ‖cip x y‖ ≤ Real.sqrt (nsq x) * Real.sqrt (nsq y) := by
  unfold cip
  have h1 : ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, norm_star]
  have h2 : ∑ i, ‖x i‖ * ‖y i‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have e1 : nsq x = ∑ i, ‖x i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  have e2 : nsq y = ∑ i, ‖y i‖ ^ 2 := by
    unfold nsq; exact Finset.sum_congr rfl (fun i _ => Complex.normSq_eq_norm_sq _)
  rw [e1, e2]
  exact le_trans h1 h2


section Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary of eigenvectors. -/
noncomputable def Umat {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma U_mul_star {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Umat hA * (Umat hA)ᴴ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  exact this

lemma star_mul_U {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Umat hA)ᴴ * Umat hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose] at this
  exact this

lemma spec_A {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = Umat hA * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (Umat hA)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

lemma quad_diag (U : Matrix ι ι ℂ) (d : ι → ℂ) (x : ι → ℂ) :
    cip x ((U * Matrix.diagonal d * Uᴴ) *ᵥ x) =
      ∑ i, d i * (Complex.normSq ((Uᴴ *ᵥ x) i) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cip_mulVec]
  unfold cip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

lemma nsq_unitary (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (x : ι → ℂ) : nsq (Uᴴ *ᵥ x) = nsq x := by
  have h : cip (Uᴴ *ᵥ x) (Uᴴ *ᵥ x) = cip x x := by
    rw [← cip_mulVec x U (Uᴴ *ᵥ x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [cip_self, cip_self] at h
  exact_mod_cast h

lemma diag_herm (U : Matrix ι ι ℂ) (d : ι → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
  simp only [Matrix.mul_assoc]

lemma diag_mul_diag (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (d e : ι → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  have : (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ) =
      U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

lemma quad_diag_re (U : Matrix ι ι ℂ) (d : ι → ℝ) (x : ι → ℂ) :
    (cip x ((U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) *ᵥ x)).re =
      ∑ i, d i * Complex.normSq ((Uᴴ *ᵥ x) i) := by
  rw [quad_diag, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

end Spec


variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

lemma cip_eq_inner (x y : κ → ℂ) : cip x y = CollectivityEntanglement.inner x y := rfl

lemma vnorm_sq_nsq (x : κ → ℂ) : vnorm x ^ 2 = nsq x := by
  unfold vnorm nsq
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

lemma specAsc_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) :
    specAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
  unfold specAsc
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  have hre : M.charpoly.roots.map Complex.re = M.charpoly.roots.map RCLike.re := by
    congr 1
  rw [hre]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

lemma E0_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 1 ≤ Fintype.card τ) :
    E0 M = hM.eigenvalues₀ ⟨Fintype.card τ - 1, by omega⟩ := by
  unfold E0
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp

lemma E1_eq {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    E1 M = hM.eigenvalues₀ ⟨Fintype.card τ - 2, by omega⟩ := by
  unfold E1
  rw [specAsc_eq hM, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse,
    List.getElem_ofFn]
  congr 1
  ext
  simp
  omega

/-- Eigenvectors: the columns of the eigenvector unitary. -/
noncomputable def uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) : τ → ℂ :=
  Umat hM *ᵥ Pi.single i 1

lemma Ustar_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    (Umat hM)ᴴ *ᵥ uvec hM i = Pi.single i 1 := by
  unfold uvec
  rw [Matrix.mulVec_mulVec, star_mul_U, Matrix.one_mulVec]

lemma M_uvec {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (i : τ) :
    M *ᵥ uvec hM i = ((hM.eigenvalues i : ℝ) : ℂ) • uvec hM i := by
  unfold uvec Umat
  rw [Matrix.IsHermitian.eigenvectorUnitary_mulVec, hM.mulVec_eigenvectorBasis]
  funext j
  simp [Complex.real_smul]

lemma rayleigh {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    (cip x (M *ᵥ x)).re = ∑ i, hM.eigenvalues i * Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  have hs := spec_A hM
  conv_lhs => rw [hs]
  exact quad_diag_re _ _ _

lemma nsq_U {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) :
    nsq x = ∑ i, Complex.normSq (((Umat hM)ᴴ *ᵥ x) i) := by
  rw [← nsq_unitary (Umat hM) (U_mul_star hM) x]
  rfl

lemma Ustar_apply {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (x : τ → ℂ) (i : τ) :
    ((Umat hM)ᴴ *ᵥ x) i = cip (uvec hM i) x := by
  unfold uvec cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

lemma cip_mulVec' {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : ι → ℂ) (M : Matrix ι ι' ℂ)
    (y : ι' → ℂ) : cip x (M *ᵥ y) = cip (Mᴴ *ᵥ x) y := by
  unfold cip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
    star_mul, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma idx_facts {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card τ) :
    ∃ i0 i1 : τ, i0 ≠ i1 ∧ hM.eigenvalues i0 = E0 M ∧ hM.eigenvalues i1 = E1 M ∧
      (∀ i, E0 M ≤ hM.eigenvalues i) ∧ (∀ i, i ≠ i0 → E1 M ≤ hM.eigenvalues i) := by
  set N := Fintype.card τ with hNdef
  set e := Fintype.equivOfCardEq (Fintype.card_fin N) with he
  have hev : ∀ i, hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := fun i => rfl
  refine ⟨e ⟨N - 1, by omega⟩, e ⟨N - 2, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := e.injective h
    simp only [Fin.mk.injEq] at this
    omega
  · rw [hev, Equiv.symm_apply_apply, E0_eq hM (by omega)]
  · rw [hev, Equiv.symm_apply_apply, E1_eq hM hN]
  · intro i
    rw [E0_eq hM (by omega), hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 1
    have := (e.symm i).isLt
    omega
  · intro i hi
    rw [E1_eq hM hN, hev]
    apply hM.eigenvalues₀_antitone
    show (e.symm i).val ≤ N - 2
    have h1 : e.symm i ≠ ⟨N - 1, by omega⟩ := by
      intro h; apply hi; rw [← h, Equiv.apply_symm_apply]
    have h2 := (e.symm i).isLt
    have h3 : (e.symm i).val ≠ N - 1 := fun h => h1 (Fin.ext h)
    omega

lemma cip_sub_left (x y z : κ → ℂ) : cip (x - y) z = cip x z - cip y z := by
  unfold cip
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply, star_sub]
  ring

lemma cip_add_left' (x y z : κ → ℂ) : cip (x + y) z = cip x z + cip y z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply, star_add]
  ring

lemma cip_add_right' (x y z : κ → ℂ) : cip x (y + z) = cip x y + cip x z := by
  unfold cip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

lemma nsq_eq_re (x : κ → ℂ) : nsq x = (cip x x).re := by
  rw [cip_self]; simp

end A4CL6


namespace A4CL7

open A4CL6

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma cip_proj (R : Matrix κ κ ℂ) (hR : IsOrthProj R) (v : κ → ℂ) :
    cip v (R *ᵥ v) = (nsq (R *ᵥ v) : ℂ) := by
  rw [← cip_self]
  have h1 : R *ᵥ v = R *ᵥ (R *ᵥ v) := by rw [Matrix.mulVec_mulVec, hR.2]
  conv_lhs => rw [h1]
  rw [cip_mulVec, hR.1.eq]

lemma proj_orth (N : ℕ) (R : ℕ → Matrix κ κ ℂ) (hRproj : ∀ x, x ≤ N → IsOrthProj (R x))
    (hRsum : ∑ x ∈ Finset.range (N + 1), R x = 1) (x y : ℕ) (hx : x ≤ N) (hy : y ≤ N)
    (hxy : x ≠ y) : R y * R x = 0 := by
  have hv : ∀ v : κ → ℂ, R y *ᵥ (R x *ᵥ v) = 0 := by
    intro v
    set w := R x *ᵥ v with hw
    have hRxw : R x *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, (hRproj x hx).2]
    have hsum : nsq w = ∑ z ∈ Finset.range (N + 1), nsq (R z *ᵥ w) := by
      have h1 : cip w w = ∑ z ∈ Finset.range (N + 1), cip w (R z *ᵥ w) := by
        have hid : (∑ z ∈ Finset.range (N + 1), R z) *ᵥ w = w := by rw [hRsum, Matrix.one_mulVec]
        calc cip w w = cip w ((∑ z ∈ Finset.range (N + 1), R z) *ᵥ w) := by rw [hid]
          _ = _ := by
            rw [Matrix.sum_mulVec]
            unfold cip
            simp only [Finset.sum_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
      have h2 := congrArg Complex.re h1
      rw [← nsq_eq_re, Complex.re_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      rw [cip_proj _ (hRproj z (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hz))]
      simp
    have hsplit := Finset.add_sum_erase (Finset.range (N + 1)) (fun z => nsq (R z *ᵥ w))
      (Finset.mem_range.mpr (by omega : x < N + 1))
    simp only [hRxw] at hsplit
    have hzero : ∑ z ∈ (Finset.range (N + 1)).erase x, nsq (R z *ᵥ w) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => nsq_nonneg (R z *ᵥ w))).mp hzero y
      (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_range.mpr (by omega)⟩)
    funext i
    have hi : Complex.normSq ((R y *ᵥ w) i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg ((R y *ᵥ w) j))).mp
        hall i (Finset.mem_univ _)
      exact this
    exact Complex.normSq_eq_zero.mp hi
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at this
  simpa using this

lemma vnorm_eq_sqrt (v : κ → ℂ) : vnorm v = Real.sqrt (nsq v) := rfl

lemma vnorm_eq_euclid' (v : κ → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_eq_norm_sq]

lemma vnorm_mulVec_le' (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    vnorm (M *ᵥ v) ≤ CollectivityEntanglement.opNorm M * vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid']
  unfold CollectivityEntanglement.opNorm
  have h := (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

lemma vnorm_add_le' (u v : κ → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_euclid', vnorm_eq_euclid', vnorm_eq_euclid']
  exact norm_add_le _ _

lemma norm_cip_le' (x y : κ → ℂ) : ‖cip x y‖ ≤ vnorm x * vnorm y := by
  have h := norm_cip_le x y
  simpa [vnorm_eq_sqrt] using h

section Shells

variable (N : ℕ) (R : ℕ → Matrix κ κ ℂ)

/-- Sum of the shell projections over a finite set of indices. -/
noncomputable def Qs (S : Finset ℕ) : Matrix κ κ ℂ := ∑ y ∈ S, R y

variable {N R}

lemma Qs_herm (hR : ∀ x, IsOrthProj (R x)) (S : Finset ℕ) : (Qs R S)ᴴ = Qs R S := by
  unfold Qs
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun x _ => (hR x).1.eq)

lemma Qs_mul_R (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (x : ℕ) : Qs R S * R x = if x ∈ S then R x else 0 := by
  unfold Qs
  rw [Finset.sum_mul]
  split_ifs with hx
  · rw [Finset.sum_eq_single x]
    · exact (hR x).2
    · intro y _ hy; exact horth x y (Ne.symm hy)
    · intro h; exact absurd hx h
  · apply Finset.sum_eq_zero
    intro y hy
    exact horth x y (fun h => hx (h ▸ hy))

lemma Qs_idem (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : Qs R S * Qs R S = Qs R S := by
  conv_lhs => rw [show Qs R S * Qs R S = ∑ x ∈ S, Qs R S * R x by unfold Qs; rw [Finset.mul_sum]]
  rw [Finset.sum_congr rfl (fun x hx => by rw [Qs_mul_R hR horth, if_pos hx])]
  rfl

lemma Qs_proj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) : IsOrthProj (Qs R S) :=
  ⟨Qs_herm hR S, Qs_idem hR horth S⟩

lemma Qs_disj (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S T : Finset ℕ) (hST : Disjoint S T) : Qs R S * Qs R T = 0 := by
  have h : Qs R S * Qs R T = ∑ x ∈ T, Qs R S * R x := by
    show Qs R S * (∑ x ∈ T, R x) = _
    rw [Finset.mul_sum]
  rw [h]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Qs_mul_R hR horth, if_neg (Finset.disjoint_right.mp hST hx)]

lemma nsq_Qs (hR : ∀ x, IsOrthProj (R x)) (horth : ∀ x y, x ≠ y → R y * R x = 0)
    (S : Finset ℕ) (v : κ → ℂ) : nsq (Qs R S *ᵥ v) = ∑ y ∈ S, nsq (R y *ᵥ v) := by
  have h1 := cip_proj _ (Qs_proj hR horth S) v
  have h2 : cip v (Qs R S *ᵥ v) = ∑ y ∈ S, cip v (R y *ᵥ v) := by
    unfold Qs
    rw [Matrix.sum_mulVec]
    unfold cip
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [cip_proj _ (hR y)]
  simp

end Shells

/-- Gap inequality in terms of the overlap with the ground state. -/
lemma hlow_gen (H : Matrix κ κ ℂ) (hH : H.IsHermitian) (Ω : κ → ℂ) (E Δ : ℝ)
    (hΩ : IsGappedGroundState H Ω E Δ) (φ : κ → ℂ) :
    Δ * (nsq φ - Complex.normSq (cip Ω φ)) ≤ (cip φ ((H - (E : ℂ) • 1) *ᵥ φ)).re := by
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  set M : Matrix κ κ ℂ := H - (E : ℂ) • 1 with hMdef
  have hMh : Mᴴ = M := by
    rw [hMdef, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hMΩ : M *ᵥ Ω = 0 := by
    rw [hMdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hnsqΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have hcipΩΩ : cip Ω Ω = 1 := by rw [cip_self, hnsqΩ]; simp
  set a := cip Ω φ with ha
  set ψ : κ → ℂ := φ - a • Ω with hψ
  have hψΩ : cip Ω ψ = 0 := by
    rw [hψ, cip_sub_right, cip_smul_right, hcipΩΩ, ← ha]; ring
  have hψΩ' : cip ψ Ω = 0 := by rw [cip_swap, hψΩ, star_zero]
  have hφ : φ = ψ + a • Ω := by rw [hψ]; abel
  have hnsq : nsq φ = nsq ψ + Complex.normSq a := by
    have h1 : cip φ φ = cip ψ ψ + (Complex.normSq a : ℂ) := by
      rw [hφ, cip_add_left', cip_add_right', cip_add_right', cip_smul_right, cip_smul_right,
        cip_smul_left, cip_smul_left, hψΩ, hψΩ', hcipΩΩ]
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [nsq_eq_re, nsq_eq_re, h1, Complex.add_re, Complex.ofReal_re]
  have hMφ : M *ᵥ φ = M *ᵥ ψ := by
    rw [hφ, Matrix.mulVec_add, Matrix.mulVec_smul, hMΩ, smul_zero, add_zero]
  have hq : (cip φ (M *ᵥ φ)).re = (cip ψ (M *ᵥ ψ)).re := by
    rw [hMφ]
    have h0 : cip Ω (M *ᵥ ψ) = 0 := by rw [cip_mulVec, hMh, hMΩ]; simp [cip]
    rw [hφ, cip_add_left', cip_smul_left, h0, mul_zero, add_zero]
  rw [hq]
  have h := hgap ψ hψΩ
  rw [vnorm_sq_nsq] at h
  rw [hnsq]
  simp only [add_sub_cancel_right]
  exact h

lemma Ioc_eq_Ico' (z N : ℕ) : Finset.Ioc z N = Finset.Ico (z + 1) (N + 1) := by
  ext y; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

lemma ceil_half (a : ℕ) : (⌈(a : ℝ) / 2⌉ : ℝ) = (((a + 1) / 2 : ℕ) : ℝ) := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' a
  · subst hq
    have h1 : (2 * q + 1) / 2 = q := by omega
    rw [h1]
    have h2 : ((2 * q : ℕ) : ℝ) / 2 = ((q : ℤ) : ℝ) := by push_cast; ring
    rw [h2, Int.ceil_intCast]
    push_cast; rfl
  · subst hq
    have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1]
    have : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉ = (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [this]
    push_cast
    ring

lemma theta_le (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    8 * ρ ^ 2 / (1 + 8 * ρ ^ 2) ≤ ρ ^ (1 / 2 : ℝ) := by
  set u := ρ ^ (1 / 2 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h0 _
  have hu2 : u ^ 2 = ρ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hu1 : u < 1 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  rw [← hu2]
  nlinarith [sq_nonneg (u - 3 / 4), sq_nonneg (u ^ 2 - 3 / 4 * u), mul_pos hu0 hu0,
    sq_nonneg (2 * u ^ 2 - u - 1 / 2), sq_nonneg (u ^ 2 - u)]

end A4CL7

set_option maxHeartbeats 4000000 in
open A4CL6 A4CL7 in
theorem solution {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : K.IsHermitian)
    (ω : κ → ℂ) (E δ : ℝ) (hδ : 0 < δ) (hω : IsGappedGroundState K ω E δ) (N : ℕ)
    (R : ℕ → Matrix κ κ ℂ) (hRproj : ∀ x, x ≤ N → IsOrthProj (R x)) (hRzero : ∀ x, N < x → R x = 0)
    (hRsum : ∑ x ∈ Finset.range (N + 1), R x = 1)
    (hband : ∀ x y : ℕ, 2 < Int.natAbs ((y : ℤ) - x) → R y * K * R x = 0)
    (mstar : ℕ)
    (hm1 : 1 / 2 ≤ vnorm ((∑ y ∈ Finset.range (mstar + 1), R y) *ᵥ ω) ^ 2)
    (hm2 : ∀ m, m < mstar → vnorm ((∑ y ∈ Finset.range (m + 1), R y) *ᵥ ω) ^ 2 < 1 / 2)
    (z : ℕ) (hz : mstar < z) :
    let j : ℕ → ℝ := fun x => opNorm (R (x + 1) * K * R x) + opNorm (R (x + 2) * K * R x)
    let Jmax : ℝ := (Finset.Icc mstar z).sup' (Finset.nonempty_Icc.mpr hz.le) j
    let ρ : ℝ := Jmax / δ
    let tail : ℝ := vnorm ((∑ y ∈ Finset.Ioc z N, R y) *ᵥ ω)
    ((0 < ρ ∧ ρ < 1) →
      tail ≤ (8 * ρ ^ 2 / (1 + 8 * ρ ^ 2)) ^ ((1 / 2 : ℝ) * (⌈((z - mstar : ℕ) : ℝ) / 2⌉ : ℝ)) ∧
      (8 * ρ ^ 2 / (1 + 8 * ρ ^ 2)) ^ ((1 / 2 : ℝ) * (⌈((z - mstar : ℕ) : ℝ) / 2⌉ : ℝ)) ≤
        ρ ^ (((z - mstar : ℕ) : ℝ) / 8)) ∧
    (Jmax = 0 → (∑ y ∈ Finset.Ioc z N, R y) *ᵥ ω = 0) := by
  intro j Jmax ρ tail
  have hA1 : z - mstar + 1 = z + 1 - mstar := by omega
  have hA3 : 1 ≤ (z + 1 - mstar) / 2 := by omega
  have hdz : z + 1 = mstar + (z + 1 - mstar) := by omega
  have hR : ∀ x, IsOrthProj (R x) := by
    intro x
    by_cases hx : x ≤ N
    · exact hRproj x hx
    · rw [hRzero x (by omega)]
      exact ⟨by simp [Matrix.IsHermitian], by simp⟩
  have horth : ∀ x y, x ≠ y → R y * R x = 0 := by
    intro x y hxy
    by_cases hx : x ≤ N
    · by_cases hy : y ≤ N
      · exact proj_orth N R hRproj hRsum x y hx hy hxy
      · rw [hRzero y (by omega), Matrix.zero_mul]
    · rw [hRzero x (by omega), Matrix.mul_zero]
  have hnsqω : nsq ω = 1 := by rw [← vnorm_sq_nsq, hω.1]; norm_num
  set T : ℕ → ℝ := fun k => nsq (Qs R (Finset.Ico k (N + 1)) *ᵥ ω) with hT
  have hTsum : ∀ k, T k = ∑ y ∈ Finset.Ico k (N + 1), nsq (R y *ᵥ ω) := fun k => nsq_Qs hR horth _ ω
  have htot : ∑ y ∈ Finset.range (N + 1), nsq (R y *ᵥ ω) = 1 := by
    rw [← nsq_Qs hR horth, show Qs R (Finset.range (N + 1)) = 1 from hRsum, Matrix.one_mulVec, hnsqω]
  have hT0 : ∀ k, 0 ≤ T k := fun k => nsq_nonneg _
  have hT1 : ∀ k, T k ≤ 1 := by
    intro k
    rw [hTsum, ← htot]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy; simp only [Finset.mem_Ico] at hy; exact Finset.mem_range.mpr hy.2
    · intro y _ _; exact nsq_nonneg _
  have hThalf : ∀ k, mstar + 1 ≤ k → T k ≤ 1 / 2 := by
    intro k hk
    by_cases hkN : k ≤ N + 1
    · have hsplit := Finset.sum_range_add_sum_Ico (fun y => nsq (R y *ᵥ ω)) hkN
      rw [htot] at hsplit
      have hm : 1 / 2 ≤ ∑ y ∈ Finset.range k, nsq (R y *ᵥ ω) := by
        have h1 : vnorm ((∑ y ∈ Finset.range (mstar + 1), R y) *ᵥ ω) ^ 2 =
            ∑ y ∈ Finset.range (mstar + 1), nsq (R y *ᵥ ω) := by
          rw [vnorm_sq_nsq]; exact nsq_Qs hR horth _ ω
        rw [h1] at hm1
        refine le_trans hm1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => nsq_nonneg _))
        intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
      rw [hTsum]; linarith
    · rw [hTsum, Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  have hj0 : ∀ x, 0 ≤ j x := fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hjJ : ∀ x, mstar ≤ x → x ≤ z → j x ≤ Jmax := by
    intro x h1 h2
    exact Finset.le_sup' j (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hrec : ∀ k, mstar + 2 ≤ k → k ≤ z + 1 → δ ^ 2 * T k ≤ 8 * Jmax ^ 2 * (T (k - 2) - T k) := by
    intro k hk1 hk2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hTmono : T (k' + 2) ≤ T k' := by
      rw [hTsum, hTsum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; simp only [Finset.mem_Ico] at hy ⊢; omega
      · intro y _ _; exact nsq_nonneg _
    by_cases hkN : N + 1 < k' + 2
    · have hTk : T (k' + 2) = 0 := by rw [hTsum, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      rw [hTk, mul_zero]
      have := hT0 k'
      have := hTmono
      nlinarith [sq_nonneg Jmax]
    push Not at hkN
    set G := Qs R (Finset.Ico (k' + 2) (N + 1)) with hG
    set L := Qs R (Finset.range (k' + 2)) with hL
    have hGL : L + G = 1 := by
      rw [hL, hG]
      unfold Qs
      rw [Finset.sum_range_add_sum_Ico _ hkN]
      exact hRsum
    have hGLz : G * L = 0 := by
      apply Qs_disj hR horth
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Ico, Finset.mem_range] at hy1 hy2
      omega
    have hGp : IsOrthProj G := Qs_proj hR horth _
    set v := G *ᵥ ω with hv
    have hnsqv : nsq v = T (k' + 2) := rfl
    set Kt : Matrix κ κ ℂ := K - (E : ℂ) • 1 with hKt
    have hKtω : Kt *ᵥ ω = 0 := by
      rw [hKt, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hω.2.1, sub_self]
    have hlow := hlow_gen K hK ω E δ hω v
    have hcipωv : cip ω v = ((T (k' + 2) : ℝ) : ℂ) := cip_proj G hGp ω
    rw [hcipωv, Complex.normSq_ofReal, hnsqv] at hlow
    -- the off-diagonal part
    have hKv : cip v (Kt *ᵥ v) = -cip v ((G * K * L) *ᵥ ω) := by
      have hvG : v = G *ᵥ v := by rw [hv, Matrix.mulVec_mulVec, hGp.2]
      have h1 : cip v (Kt *ᵥ v) = cip v (G *ᵥ (Kt *ᵥ v)) := by
        have e1 : cip (G *ᵥ v) (Kt *ᵥ v) = cip v (Gᴴ *ᵥ (Kt *ᵥ v)) := by
          rw [cip_mulVec v Gᴴ, Matrix.conjTranspose_conjTranspose]
        rw [hGp.1.eq] at e1
        rw [← e1, ← hvG]
      rw [h1]
      have hGω : v = ω - L *ᵥ ω := by
        rw [hv, show G = 1 - L by rw [← hGL]; abel, Matrix.sub_mulVec, Matrix.one_mulVec]
      have h2 : G *ᵥ (Kt *ᵥ v) = -((G * K * L) *ᵥ ω) := by
        rw [hGω, Matrix.mulVec_sub, hKtω, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hKt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, hGLz, smul_zero, sub_zero]
      rw [h2]
      simp [cip, Finset.sum_neg_distrib]
    -- bandwidth reduction
    have hLsplit : L = Qs R (Finset.range k') + R k' + R (k' + 1) := by
      rw [hL]; unfold Qs
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hfar : G * K * Qs R (Finset.range k') = 0 := by
      unfold Qs
      rw [Matrix.mul_sum]
      apply Finset.sum_eq_zero
      intro y hy
      rw [hG]; unfold Qs
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro y' hy'
      simp only [Finset.mem_range] at hy
      simp only [Finset.mem_Ico] at hy'
      apply hband
      omega
    have hnear0 : G * K * R k' = R (k' + 2) * K * R k' := by
      rw [hG]; unfold Qs
      rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_eq_single (k' + 2)]
      · intro y' hy' hne
        simp only [Finset.mem_Ico] at hy'
        apply hband
        omega
      · intro hnot
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        rw [hRzero (k' + 2) (by omega), Matrix.zero_mul, Matrix.zero_mul]
    have hnear1 : G * K * R (k' + 1) = R (k' + 2) * K * R (k' + 1) + R (k' + 3) * K * R (k' + 1) := by
      rw [hG]; unfold Qs
      rw [Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_eq_add (k' + 2) (k' + 3) (by omega)]
      · intro y' hy' hne
        simp only [Finset.mem_Ico] at hy'
        apply hband
        omega
      · intro hnot
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        rw [hRzero (k' + 2) (by omega), Matrix.zero_mul, Matrix.zero_mul]
      · intro hnot
        simp only [Finset.mem_Ico, not_and, not_lt] at hnot
        rw [hRzero (k' + 3) (by omega), Matrix.zero_mul, Matrix.zero_mul]
    have hGKL : (G * K * L) *ᵥ ω = (R (k' + 2) * K * R k') *ᵥ (R k' *ᵥ ω) +
        ((R (k' + 2) * K * R (k' + 1)) *ᵥ (R (k' + 1) *ᵥ ω) +
          (R (k' + 3) * K * R (k' + 1)) *ᵥ (R (k' + 1) *ᵥ ω)) := by
      rw [hLsplit, Matrix.mul_add, Matrix.mul_add, hfar, zero_add, hnear0, hnear1,
        Matrix.add_mulVec, Matrix.add_mulVec]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc (R (k' + 2) * K) (R k') (R k'), (hR k').2,
        Matrix.mul_assoc (R (k' + 2) * K) (R (k' + 1)) (R (k' + 1)), (hR (k' + 1)).2,
        Matrix.mul_assoc (R (k' + 3) * K) (R (k' + 1)) (R (k' + 1)), (hR (k' + 1)).2]
    set a := vnorm (R k' *ᵥ ω) with ha
    set b := vnorm (R (k' + 1) *ᵥ ω) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hnormGKL : vnorm ((G * K * L) *ᵥ ω) ≤ Jmax * (a + b) := by
      rw [hGKL]
      have e1 := vnorm_mulVec_le' (R (k' + 2) * K * R k') (R k' *ᵥ ω)
      have e2 := vnorm_mulVec_le' (R (k' + 2) * K * R (k' + 1)) (R (k' + 1) *ᵥ ω)
      have e3 := vnorm_mulVec_le' (R (k' + 3) * K * R (k' + 1)) (R (k' + 1) *ᵥ ω)
      have hj1 : opNorm (R (k' + 2) * K * R k') ≤ Jmax := by
        refine le_trans ?_ (hjJ k' (by omega) (by omega))
        show opNorm (R (k' + 2) * K * R k') ≤ opNorm (R (k' + 1) * K * R k') + opNorm (R (k' + 2) * K * R k')
        have := norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (R (k' + 1) * K * R k'))
        unfold CollectivityEntanglement.opNorm at *
        linarith
      have hj2 : opNorm (R (k' + 2) * K * R (k' + 1)) + opNorm (R (k' + 3) * K * R (k' + 1)) ≤ Jmax :=
        hjJ (k' + 1) (by omega) (by omega)
      have hn1 : 0 ≤ opNorm (R (k' + 2) * K * R (k' + 1)) := norm_nonneg _
      have hn2 : 0 ≤ opNorm (R (k' + 3) * K * R (k' + 1)) := norm_nonneg _
      set X1 := (R (k' + 2) * K * R k') *ᵥ (R k' *ᵥ ω) with hX1
      set X2 := (R (k' + 2) * K * R (k' + 1)) *ᵥ (R (k' + 1) *ᵥ ω) with hX2
      set X3 := (R (k' + 3) * K * R (k' + 1)) *ᵥ (R (k' + 1) *ᵥ ω) with hX3
      have s1 := vnorm_add_le' X1 (X2 + X3)
      have s2 := vnorm_add_le' X2 X3
      calc vnorm (X1 + (X2 + X3)) ≤ vnorm X1 + (vnorm X2 + vnorm X3) := by linarith
        _ ≤ opNorm (R (k' + 2) * K * R k') * a + (opNorm (R (k' + 2) * K * R (k' + 1)) * b +
            opNorm (R (k' + 3) * K * R (k' + 1)) * b) := by linarith
        _ ≤ Jmax * a + Jmax * b := by
            have h1 := mul_le_mul_of_nonneg_right hj1 ha0
            have h2 := mul_le_mul_of_nonneg_right hj2 hb0
            have h3 : opNorm (R (k' + 2) * K * R (k' + 1)) * b + opNorm (R (k' + 3) * K * R (k' + 1)) * b =
                (opNorm (R (k' + 2) * K * R (k' + 1)) + opNorm (R (k' + 3) * K * R (k' + 1))) * b := by ring
            linarith
        _ = Jmax * (a + b) := by ring
    have hab : a ^ 2 + b ^ 2 = T k' - T (k' + 2) := by
      rw [ha, hb, vnorm_sq_nsq, vnorm_sq_nsq, hTsum, hTsum]
      rw [← Finset.sum_Ico_consecutive _ (show k' ≤ k' + 2 by omega) (show k' + 2 ≤ N + 1 by omega)]
      rw [Finset.sum_Ico_succ_top (show k' ≤ k' + 1 by omega), Finset.sum_Ico_succ_top le_rfl,
        Finset.Ico_self, Finset.sum_empty]
      ring
    -- combine
    have hJ0 : 0 ≤ Jmax := le_trans (hj0 mstar) (hjJ mstar le_rfl hz.le)
    set t := vnorm v with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = T (k' + 2) := by rw [ht, vnorm_sq_nsq, hnsqv]
    have hre : (cip v (Kt *ᵥ v)).re ≤ t * (Jmax * (a + b)) := by
      rw [hKv, Complex.neg_re]
      calc -(cip v ((G * K * L) *ᵥ ω)).re ≤ ‖cip v ((G * K * L) *ᵥ ω)‖ := by
            have := Complex.abs_re_le_norm (cip v ((G * K * L) *ᵥ ω))
            linarith [neg_abs_le (cip v ((G * K * L) *ᵥ ω)).re]
        _ ≤ t * vnorm ((G * K * L) *ᵥ ω) := norm_cip_le' _ _
        _ ≤ t * (Jmax * (a + b)) := mul_le_mul_of_nonneg_left hnormGKL ht0
    have hhalf := hThalf (k' + 2) (by omega)
    have hmain : δ * t ^ 2 / 2 ≤ t * (Jmax * (a + b)) := by
      have hlow' : δ * (T (k' + 2) - T (k' + 2) ^ 2) ≤ (cip v (Kt *ᵥ v)).re := by rw [sq]; exact hlow
      have : δ * (T (k' + 2) - T (k' + 2) ^ 2) ≤ t * (Jmax * (a + b)) := le_trans hlow' hre
      rw [← ht2] at this hhalf
      have h3 : δ * t ^ 2 / 2 ≤ δ * (t ^ 2 - (t ^ 2) ^ 2) := by
        have : t ^ 2 / 2 ≤ t ^ 2 - (t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
        nlinarith
      linarith
    rw [← hab, ← ht2]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]
      have := mul_nonneg (sq_nonneg Jmax) (add_nonneg (sq_nonneg a) (sq_nonneg b))
      nlinarith
    · have h4 : δ * t / 2 ≤ Jmax * (a + b) := by
        have := hmain
        rw [show δ * t ^ 2 / 2 = t * (δ * t / 2) by ring] at this
        exact le_of_mul_le_mul_left this hpos
      have h5 : (δ * t / 2) ^ 2 ≤ (Jmax * (a + b)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) h4
      have h6 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
      have h7 : Jmax ^ 2 * (a + b) ^ 2 ≤ Jmax ^ 2 * (2 * (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
      have e1 : (δ * t / 2) ^ 2 = δ ^ 2 * t ^ 2 / 4 := by ring
      have e2 : (Jmax * (a + b)) ^ 2 = Jmax ^ 2 * (a + b) ^ 2 := by ring
      rw [e1, e2] at h5
      linarith
  -- contraction factor
  set θ : ℝ := 8 * ρ ^ 2 / (1 + 8 * ρ ^ 2) with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have hθ' : θ = 8 * Jmax ^ 2 / (δ ^ 2 + 8 * Jmax ^ 2) := by
    rw [hθ]
    show 8 * (Jmax / δ) ^ 2 / (1 + 8 * (Jmax / δ) ^ 2) = _
    have hδ2 : δ ^ 2 ≠ 0 := by positivity
    field_simp
  have hstep : ∀ k, mstar + 2 ≤ k → k ≤ z + 1 → T k ≤ θ * T (k - 2) := by
    intro k hk1 hk2
    have h := hrec k hk1 hk2
    rw [hθ', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have e1 : T k * (δ ^ 2 + 8 * Jmax ^ 2) = δ ^ 2 * T k + 8 * Jmax ^ 2 * T k := by ring
    have e2 : 8 * Jmax ^ 2 * (T (k - 2) - T k) = 8 * Jmax ^ 2 * T (k - 2) - 8 * Jmax ^ 2 * T k := by
      ring
    rw [e1]
    rw [e2] at h
    linarith
  have hiter : ∀ d k, k = mstar + d → k ≤ z + 1 → T k ≤ θ ^ (d / 2) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hk hkz
      by_cases hd : d < 2
      · have : d / 2 = 0 := by omega
        rw [this, pow_zero]; exact hT1 k
      · have h1 := hstep k (by omega) hkz
        have h2 := ih (d - 2) (by omega) (k - 2) (by omega) (by omega)
        have hdiv : d / 2 = (d - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        calc T k ≤ θ * T (k - 2) := h1
          _ ≤ θ * θ ^ ((d - 2) / 2) := mul_le_mul_of_nonneg_left h2 hθ0
          _ = θ ^ ((d - 2) / 2) * θ := by ring
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (z + 1 - mstar) / 2 := ⟨_, rfl⟩
  have hTz : T (z + 1) ≤ θ ^ c := by
    have h := hiter (z + 1 - mstar) (z + 1) hdz le_rfl
    rw [hc]
    exact h
  have hIoc : Finset.Ioc z N = Finset.Ico (z + 1) (N + 1) := Ioc_eq_Ico' z N
  have htail : tail = Real.sqrt (T (z + 1)) := by
    show vnorm ((∑ y ∈ Finset.Ioc z N, R y) *ᵥ ω) = Real.sqrt (nsq (Qs R (Finset.Ico (z + 1) (N + 1)) *ᵥ ω))
    rw [hIoc]
    exact vnorm_eq_sqrt _
  have hceil : (⌈((z - mstar : ℕ) : ℝ) / 2⌉ : ℝ) = (c : ℝ) := by
    rw [ceil_half, hc, hA1]
  refine ⟨?_, ?_⟩
  · intro hρ
    obtain ⟨hρ0, hρ1⟩ := hρ
    rw [hceil]
    refine ⟨?_, ?_⟩
    · rw [htail]
      calc Real.sqrt (T (z + 1)) ≤ Real.sqrt (θ ^ c) := Real.sqrt_le_sqrt hTz
        _ = θ ^ ((1 / 2 : ℝ) * (c : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ0]
            ring_nf
    · have hθρ : θ ≤ ρ ^ (1 / 2 : ℝ) := theta_le ρ hρ0 hρ1
      calc θ ^ ((1 / 2 : ℝ) * (c : ℝ)) ≤ (ρ ^ (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) * (c : ℝ)) :=
            Real.rpow_le_rpow hθ0 hθρ (by positivity)
        _ = ρ ^ ((1 / 4 : ℝ) * (c : ℝ)) := by
            rw [← Real.rpow_mul hρ0.le]; ring_nf
        _ ≤ ρ ^ (((z - mstar : ℕ) : ℝ) / 8) := by
            apply Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le
            have : ((z - mstar : ℕ) : ℝ) / 2 ≤ (c : ℝ) := by
              rw [← hceil]; exact Int.le_ceil _
            linarith
  · intro hJ
    have hρ0 : ρ = 0 := by show Jmax / δ = 0; rw [hJ, zero_div]
    have hθz : θ = 0 := by rw [hθ, hρ0]; norm_num
    have hc1 : 1 ≤ c := by rw [hc]; exact hA3
    rw [hθz, zero_pow (Nat.one_le_iff_ne_zero.mp hc1)] at hTz
    have hT0' : T (z + 1) = 0 := le_antisymm hTz (hT0 _)
    have hzero : Qs R (Finset.Ico (z + 1) (N + 1)) *ᵥ ω = 0 := by
      have h := hT0'
      simp only [hT] at h
      unfold nsq at h
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg
        ((Qs R (Finset.Ico (z + 1) (N + 1)) *ᵥ ω) j))).mp h i (Finset.mem_univ _)
      exact Complex.normSq_eq_zero.mp this
    rw [hIoc]
    exact hzero
