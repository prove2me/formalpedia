-- Prove2me | solution 1 for CollectivityEntanglement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:57:21.390275+00:00
-- url     : https://prove2.me/submissions/3aac12f4-15c9-4ebd-83e2-8529b43fa620

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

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


namespace A4CL3

open A4CL6 A4CL7

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma vnorm_nonneg' {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma prodOp_mul (A B : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x w
  simp only [Matrix.mul_apply, prodOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma siteOp_eq (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u = prodOp (Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u) := by
  ext x y
  simp only [siteOp, prodOp]
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  have hupd : ∀ j, j ≠ i → Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j = 1 :=
    fun j hj => Function.update_of_ne hj _ _
  have h1 : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = ∏ j ∈ {i}ᶜ, (if x j = y j then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [hupd j (by simpa using hj), Matrix.one_apply]
  have h : ∏ j ∈ {i}ᶜ, Function.update (fun j => (1 : Matrix (Fin (dims j)) (Fin (dims j)) ℂ)) i u j
      (x j) (y j) = if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    rw [h1, Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h j hj; exact h j (by simpa using hj)
    · intro h j hj; exact h j (by simpa using hj)
  rw [h]
  split_ifs <;> simp

lemma prodOp_eq_zero (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (i : ι) (hi : A i = 0) :
    prodOp A = 0 := by
  ext x y
  simp only [prodOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)

lemma prodOp_herm (A : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (hA : ∀ i, (A i)ᴴ = A i) :
    (prodOp A)ᴴ = prodOp A := by
  ext x y
  simp only [Matrix.conjTranspose_apply, prodOp]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := congrFun (congrFun (hA i) (x i)) (y i)
  rw [Matrix.conjTranspose_apply] at this
  exact this

section Local

variable {m : ℕ} (v : Fin m → ℂ)

lemma unit_sum (hv : vnorm v = 1) : ∑ a, star (v a) * v a = 1 := by
  have h2 : vnorm v ^ 2 = 1 := by rw [hv]; norm_num
  rw [vnorm_sq_nsq] at h2
  have h3 : ((nsq v : ℝ) : ℂ) = 1 := by rw [h2]; simp
  rw [← cip_self] at h3
  exact h3

lemma Ploc_idem (hv : vnorm v = 1) : Ploc v * Ploc v = Ploc v := by
  ext x y
  simp only [Ploc, CollectivityEntanglement.ketbra, Matrix.mul_apply]
  have h := unit_sum v hv
  calc ∑ a, v x * star (v a) * (v a * star (v y)) = v x * star (v y) * ∑ a, star (v a) * v a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_); ring
    _ = v x * star (v y) := by rw [h, mul_one]

lemma Ploc_herm : (Ploc v)ᴴ = Ploc v := by
  ext x y
  simp [Ploc, CollectivityEntanglement.ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma Qloc_idem (hv : vnorm v = 1) : Qloc v * Qloc v = Qloc v := by
  unfold Qloc
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Ploc_idem v hv]
  abel

lemma Qloc_herm : (Qloc v)ᴴ = Qloc v := by
  unfold Qloc; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Ploc_herm]

lemma Qloc_mul_Ploc (hv : vnorm v = 1) : Qloc v * Ploc v = 0 := by
  unfold Qloc; rw [Matrix.sub_mul, Matrix.one_mul, Ploc_idem v hv, sub_self]

lemma Ploc_mul_Qloc (hv : vnorm v = 1) : Ploc v * Qloc v = 0 := by
  unfold Qloc; rw [Matrix.mul_sub, Matrix.mul_one, Ploc_idem v hv, sub_self]

end Local

/-- The one-site factors of a sector projection. -/
noncomputable def secA (e : RefVecs dims) (X S : Finset ι) (i : ι) : Matrix (Fin (dims i)) (Fin (dims i)) ℂ :=
  if i ∈ S then Qloc (e i) else if i ∈ X then Ploc (e i) else 1

lemma sector_eq (e : RefVecs dims) (X S : Finset ι) : sectorProj e X S = prodOp (secA e X S) := rfl

lemma secA_herm (e : RefVecs dims) (X S : Finset ι) (i : ι) : (secA e X S i)ᴴ = secA e X S i := by
  unfold secA
  split_ifs
  · exact Qloc_herm _
  · exact Ploc_herm _
  · exact Matrix.conjTranspose_one

lemma sector_herm (e : RefVecs dims) (X S : Finset ι) : (sectorProj e X S)ᴴ = sectorProj e X S := by
  rw [sector_eq]; exact prodOp_herm _ (secA_herm e X S)

lemma sector_mul (e : RefVecs dims) (he : e.IsUnit) (X S T : Finset ι) (hS : S ⊆ X) (hT : T ⊆ X) :
    sectorProj e X S * sectorProj e X T = if S = T then sectorProj e X S else 0 := by
  rw [sector_eq, sector_eq, prodOp_mul]
  split_ifs with hST
  · subst hST
    congr 1
    funext i
    unfold secA
    split_ifs
    · exact Qloc_idem _ (he i)
    · exact Ploc_idem _ (he i)
    · exact Matrix.one_mul 1
  · have : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      constructor
      · intro hi; exact (h i).1 hi
      · intro hi; by_contra hn; exact (h i).2 hn hi
    obtain ⟨i, hi⟩ := this
    apply prodOp_eq_zero _ i
    unfold secA
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2, if_pos (hS h1)]; exact Qloc_mul_Ploc _ (he i)
    · rw [if_neg h1, if_pos (hT h2), if_pos h2]; exact Ploc_mul_Qloc _ (he i)

lemma Q_mul_sector (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    Qproj e i * sectorProj e X S = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.one_mul]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Qloc_mul_Ploc _ (he i)

lemma sector_mul_Q (e : RefVecs dims) (he : e.IsUnit) (X S : Finset ι) (i : ι) (hi : i ∈ X) :
    sectorProj e X S * Qproj e i = if i ∈ S then sectorProj e X S else 0 := by
  unfold Qproj
  rw [siteOp_eq, sector_eq, prodOp_mul]
  split_ifs with hS
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      unfold secA
      rw [if_pos hS]
      exact Qloc_idem _ (he j)
    · rw [Function.update_of_ne hj, Matrix.mul_one]
  · apply prodOp_eq_zero _ i
    rw [Function.update_self]
    unfold secA
    rw [if_neg hS, if_pos hi]
    exact Ploc_mul_Qloc _ (he i)

lemma Q_herm (e : RefVecs dims) (i : ι) : (Qproj e i)ᴴ = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma Q_idem (e : RefVecs dims) (he : e.IsUnit) (i : ι) : Qproj e i * Qproj e i = Qproj e i := by
  unfold Qproj
  rw [siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Qloc_idem _ (he j)
  · rw [Function.update_of_ne hj, Matrix.one_mul]

lemma P_herm (e : RefVecs dims) (i : ι) : (Pproj e i)ᴴ = Pproj e i := by
  unfold Pproj
  rw [siteOp_eq]
  apply prodOp_herm
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact Ploc_herm _
  · rw [Function.update_of_ne hj]; exact Matrix.conjTranspose_one

lemma P_add_Q (e : RefVecs dims) (i : ι) : Pproj e i + Qproj e i = 1 := by
  unfold Pproj Qproj
  ext x y
  simp only [siteOp, Matrix.add_apply, Qloc]
  split_ifs with h
  · simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      simp [hxy, this]
  · have : x ≠ y := fun hxy => h (fun j _ => by rw [hxy])
    simp [Matrix.one_apply, this]

lemma piEq_herm (e : RefVecs dims) (X : Finset ι) (z : ℕ) : (piEq e X z)ᴴ = piEq e X z := by
  unfold piEq
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun S _ => sector_herm e X S)

lemma piEq_idem (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * piEq e X z = piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.mul_sum]
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [Finset.sum_eq_single S]
  · rw [sector_mul e he X S S hSX hSX, if_pos rfl]
  · intro T hT hne
    have hTX : T ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [sector_mul e he X S T hSX hTX, if_neg (Ne.symm hne)]
  · intro h; exact absurd hS h

lemma N_mul_piEq (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    (∑ i ∈ X, Qproj e i) * piEq e X z = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => Q_mul_sector e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma piEq_mul_N (e : RefVecs dims) (he : e.IsUnit) (X : Finset ι) (z : ℕ) :
    piEq e X z * (∑ i ∈ X, Qproj e i) = (z : ℂ) • piEq e X z := by
  unfold piEq
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSX : S ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hcard : S.card = z := (Finset.mem_filter.mp hS).2
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun i hi => sector_mul_Q e he X S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSX, hcard]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

end A4CL3


namespace A4P6

open A4CL6 A4CL7 A4CL3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

lemma glue1_at (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b i = s := by
  unfold glue1; simp

lemma glue1_ne (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) (j : ι)
    (h : j ≠ i) : glue1 i s b j = b ⟨j, h⟩ := by
  unfold glue1; simp [h]

lemma glue1_eq (i : ι) (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    glue1 i s b = (Equiv.piSplitAt i (fun j => Fin (dims j))).symm (s, b) := by
  funext j
  by_cases h : j = i
  · subst h; rw [glue1_at]; simp [Equiv.piSplitAt]
  · rw [glue1_ne i s b j h]; simp [Equiv.piSplitAt, h]

lemma sum_cfg (i : ι) (F : Cfg dims → ℂ) :
    ∑ x, F x = ∑ s : Fin (dims i), ∑ b : (j : {j : ι // j ≠ i}) → Fin (dims j), F (glue1 i s b) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun j => Fin (dims j))).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [glue1_eq]

lemma glue1_cond (i : ι) (s t : Fin (dims i)) (b c : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (∀ j, j ≠ i → glue1 i s b j = glue1 i t c j) ↔ b = c := by
  constructor
  · intro h
    funext ⟨j, hj⟩
    have := h j hj
    rwa [glue1_ne i s b j hj, glue1_ne i t c j hj] at this
  · intro h j hj
    rw [glue1_ne i s b j hj, glue1_ne i t c j hj, h]

lemma siteOp_mulVec_glue (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ)
    (s : Fin (dims i)) (b : (j : {j : ι // j ≠ i}) → Fin (dims j)) :
    (siteOp i u *ᵥ ψ) (glue1 i s b) = ∑ t, u s t * ψ (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · simp only [siteOp]
    rw [if_pos ((glue1_cond i s t b b).mpr rfl), glue1_at, glue1_at]
  · intro c _ hc
    simp only [siteOp]
    rw [if_neg (fun h => hc ((glue1_cond i s t b c).mp h).symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_siteOp (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ψ : Cfg dims → ℂ) :
    expect (siteOp i u) ψ = ∑ s, ∑ t, u s t * siteState ψ i t s := by
  unfold expect CollectivityEntanglement.inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec_glue, siteState, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma siteOp_mul' (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i u * siteOp i v = siteOp i (u * v) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
  · simp only [Function.update_of_ne hj, Matrix.one_mul]

lemma siteOp_ct (i : ι) (u : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    (siteOp i u)ᴴ = siteOp i uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteOp]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · have h' : ∀ j, j ≠ i → y j = x j := fun j hj => (h j hj).symm
    rw [if_pos h', if_pos h]
  · have h' : ¬ ∀ j, j ≠ i → y j = x j := fun h2 => h (fun j hj => (h2 j hj).symm)
    rw [if_neg h', if_neg h, star_zero]

lemma siteOp_one (i : ι) : siteOp (dims := dims) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases h : ∀ j, j ≠ i → x j = y j
    · have : x i ≠ y i := by
        intro hi; apply hxy; funext j; by_cases hj : j = i
        · subst hj; exact hi
        · exact h j hj
      rw [if_pos h, if_neg this, if_neg hxy]
    · rw [if_neg h, if_neg hxy]

lemma siteOp_sub (i : ι) (u v : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) :
    siteOp i (u - v) = siteOp i u - siteOp i v := by
  ext x y
  simp only [siteOp, Matrix.sub_apply]
  split_ifs <;> simp

lemma siteState_herm (ψ : Cfg dims → ℂ) (i : ι) : (siteState ψ i)ᴴ = siteState ψ i := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteState, Matrix.of_apply]
  rw [star_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [star_mul, star_star, mul_comm]

lemma siteState_psd (ψ : Cfg dims → ℂ) (i : ι) (x : Fin (dims i) → ℂ) :
    0 ≤ (cip x (siteState ψ i *ᵥ x)).re := by
  set c : ((j : {j : ι // j ≠ i}) → Fin (dims j)) → ℂ := fun b => ∑ s, star (x s) * ψ (glue1 i s b) with hc
  have h : cip x (siteState ψ i *ᵥ x) = ∑ b, c b * star (c b) := by
    unfold cip
    simp only [Matrix.mulVec, dotProduct, siteState, Matrix.of_apply, hc, star_sum, star_mul, star_star]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ s, ∑ t, ∑ b, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t)
        = ∑ s, ∑ b, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          refine Finset.sum_congr rfl (fun s _ => ?_); rw [Finset.sum_comm]
      _ = ∑ b, ∑ s, ∑ t, star (x s) * (ψ (glue1 i s b) * star (ψ (glue1 i t b)) * x t) := by
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
          ring
  rw [h, Complex.re_sum]
  refine Finset.sum_nonneg (fun b _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma siteState_trace (ψ : Cfg dims → ℂ) (i : ι) :
    ∑ s, siteState ψ i s s = ((nsq ψ : ℝ) : ℂ) := by
  simp only [siteState, Matrix.of_apply]
  unfold nsq
  push_cast
  rw [sum_cfg i (fun x => ((Complex.normSq (ψ x) : ℝ) : ℂ))]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]

lemma gap_unitary {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℂ) (hK : K.IsHermitian)
    (ω : κ → ℂ) (E δ : ℝ) (hω : IsGappedGroundState K ω E δ) (W : Matrix κ κ ℂ) (hW : Wᴴ * W = 1) :
    δ * (1 - Complex.normSq (cip ω (W *ᵥ ω))) ≤ (expect (Wᴴ * K * W) ω).re - E := by
  have h := hlow_gen K hK ω E δ hω (W *ᵥ ω)
  have hnsqω : nsq ω = 1 := by rw [← vnorm_sq_nsq, hω.1]; norm_num
  have hn : nsq (W *ᵥ ω) = 1 := by
    rw [nsq_eq_re, cip_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, ← nsq_eq_re, hnsqω]
  have hq : (cip (W *ᵥ ω) ((K - (E : ℂ) • 1) *ᵥ (W *ᵥ ω))).re = (expect (Wᴴ * K * W) ω).re - E := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right, cip_smul_right]
    have e1 : cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) = expect (Wᴴ * K * W) ω := by
      symm
      unfold expect
      rw [← cip_eq_inner]
      calc cip ω ((Wᴴ * K * W) *ᵥ ω) = cip ω (Wᴴ *ᵥ (K *ᵥ (W *ᵥ ω))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = cip (W *ᵥ ω) (K *ᵥ (W *ᵥ ω)) := by
            rw [cip_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [e1, cip_self, hn]
    simp
  rw [hn, hq] at h
  exact h

/-- A sign. -/
def sg {n : Type*} (ε : n → Bool) (a : n) : ℝ := if ε a then 1 else -1

lemma sg_sq {n : Type*} (ε : n → Bool) (a : n) : sg ε a * sg ε a = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sgn_sum {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    ∑ ε : n → Bool, sg ε a * sg ε b = if a = b then (2 : ℝ) ^ (Fintype.card n) else 0 := by
  split_ifs with hab
  · subst hab
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast; ring
  · refine Finset.sum_involution (fun ε _ => Function.update ε a (!ε a)) ?_ ?_ ?_ ?_
    · intro ε _
      simp only [sg, Function.update_self, Function.update_of_ne (Ne.symm hab)]
      cases ε a <;> simp <;> split_ifs <;> norm_num
    · intro ε _ _ h
      have := congrFun h a
      rw [Function.update_self] at this
      cases hε : ε a <;> simp [hε] at this
    · intro ε _; exact Finset.mem_univ _
    · intro ε _
      funext x
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]

lemma sign_avg {n : Type*} [Fintype n] [DecidableEq n] (lam : n → ℝ) :
    ∑ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 = (2 : ℝ) ^ (Fintype.card n) * ∑ a, lam a ^ 2 := by
  have hsq : ∀ ε : n → Bool, (∑ a, sg ε a * lam a) ^ 2 =
      ∑ a, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)); ring
  rw [Finset.sum_congr rfl (fun ε _ => hsq ε), Finset.sum_comm]
  have h2 : ∀ a, ∑ ε : n → Bool, ∑ b, (sg ε a * sg ε b) * (lam a * lam b) =
      (2 : ℝ) ^ (Fintype.card n) * lam a ^ 2 := by
    intro a
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sgn_sum]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]; ring
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.mul_sum]

lemma lamMax_ge {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian) (a : τ) :
    hM.eigenvalues a ≤ lamMax M := by
  have hpos : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨a⟩
  have hlm : lamMax M = hM.eigenvalues₀ ⟨0, hpos⟩ := by
    unfold lamMax
    rw [specAsc_eq hM, List.getLast?_reverse]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card τ = m + 1 := ⟨Fintype.card τ - 1, by omega⟩
    have : (List.ofFn hM.eigenvalues₀).head? = some (hM.eigenvalues₀ ⟨0, hpos⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_ofFn]
      simp [hpos]
    rw [this]
    rfl
  rw [hlm]
  unfold Matrix.IsHermitian.eigenvalues
  apply hM.eigenvalues₀_antitone
  show (0 : ℕ) ≤ _
  exact Nat.zero_le _

lemma eig_nonneg_of_psd {τ : Type*} [Fintype τ] [DecidableEq τ] {M : Matrix τ τ ℂ} (hM : M.IsHermitian)
    (hpsd : ∀ x, 0 ≤ (cip x (M *ᵥ x)).re) (a : τ) : 0 ≤ hM.eigenvalues a := by
  have h := rayleigh hM (uvec hM a)
  rw [Ustar_uvec] at h
  have e : ∑ i, hM.eigenvalues i * Complex.normSq ((Pi.single a (1 : ℂ) : τ → ℂ) i) = hM.eigenvalues a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [e] at h
  rw [← h]
  exact hpsd _

lemma trace_conj {τ : Type*} [Fintype τ] [DecidableEq τ] (U : Matrix τ τ ℂ) (hU : Uᴴ * U = 1) (d : τ → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * Uᴴ) = ∑ a, d a := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

end A4P6


namespace A4L5

open A4CL6 A4CL7 A4CL3 A4P6

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- Operators supported on `Z` commute with one-site operators outside `Z`. -/
lemma supported_comm (O : Op dims) (Z : Finset ι) (hO : IsSupportedOn O Z) (l : ι) (hl : l ∉ Z)
    (a : Matrix (Fin (dims l)) (Fin (dims l)) ℂ) : O * siteOp l a = siteOp l a * O := by
  obtain ⟨oZ, hoZ⟩ := hO
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- the unique contributing intermediate configurations
  rw [Finset.sum_eq_single (Function.update y l (x l)), Finset.sum_eq_single (Function.update x l (y l))]
  · rw [hoZ, hoZ]
    simp only [siteOp]
    have hr1 : restrict Z (Function.update y l (x l)) = restrict Z y := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    have hr2 : restrict Z (Function.update x l (y l)) = restrict Z x := by
      funext ⟨j, hj⟩
      simp only [restrict]
      rw [Function.update_of_ne (show j ≠ l from fun h => hl (h ▸ hj))]
    rw [hr1, hr2]
    by_cases hc : ∀ j, j ∉ Z → j ≠ l → x j = y j
    · have c1 : ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      have c2 : ∀ j, j ≠ l → Function.update y l (x l) j = y j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c3 : ∀ j, j ≠ l → x j = Function.update x l (y l) j := by
        intro j hjl; rw [Function.update_of_ne hjl]
      have c4 : ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro j hj
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]
        · rw [Function.update_of_ne hjl]; exact hc j hj hjl
      rw [if_pos c1, if_pos c2, if_pos c3, if_pos c4, Function.update_self, Function.update_self]
      ring
    · push Not at hc
      obtain ⟨j, hjZ, hjl, hne⟩ := hc
      have n1 : ¬ ∀ j, j ∉ Z → x j = Function.update y l (x l) j := by
        intro h; apply hne; rw [h j hjZ, Function.update_of_ne hjl]
      have n2 : ¬ ∀ j, j ∉ Z → Function.update x l (y l) j = y j := by
        intro h; apply hne; rw [← h j hjZ, Function.update_of_ne hjl]
      rw [if_neg n1, if_neg n2]
      ring
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → x j = w j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → w j = y j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact h2 j hl
        · rw [Function.update_of_ne hjl]; exact (h1 j hjl).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    simp only [siteOp]
    by_cases h1 : ∀ j, j ≠ l → w j = y j
    · rw [if_pos h1, hoZ]
      by_cases h2 : ∀ j, j ∉ Z → x j = w j
      · exfalso; apply hw
        funext j
        by_cases hjl : j = l
        · subst hjl; rw [Function.update_self]; exact (h2 j hl).symm
        · rw [Function.update_of_ne hjl]; exact h1 j hjl
      · rw [if_neg h2, zero_mul]
    · rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h


section Norms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma opN_mul (A B : Matrix κ κ ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opN_add (A B : Matrix κ κ ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_add]; exact norm_add_le _ _

lemma opN_sub (A B : Matrix κ κ ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold CollectivityEntanglement.opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opN_smul (c : ℂ) (A : Matrix κ κ ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold CollectivityEntanglement.opNorm; rw [map_smul, norm_smul]

lemma opN_sum {β : Type*} (s : Finset β) (A : β → Matrix κ κ ℂ) :
    opNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opNorm (A i) := by
  unfold CollectivityEntanglement.opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma opN_nonneg (A : Matrix κ κ ℂ) : 0 ≤ opNorm A := norm_nonneg _

/-- The double commutator `[X, [k, X]]`. -/
def dc (X k : Matrix κ κ ℂ) : Matrix κ κ ℂ := X * (k * X - X * k) - (k * X - X * k) * X

lemma dc_norm (X k : Matrix κ κ ℂ) : opNorm (dc X k) ≤ 4 * opNorm X ^ 2 * opNorm k := by
  unfold dc
  have e : X * (k * X - X * k) - (k * X - X * k) * X = (X * k * X - X * X * k) - (k * X * X - X * k * X) := by
    noncomm_ring
  rw [e]
  have h1 : ∀ P Q R : Matrix κ κ ℂ, opNorm (P * Q * R) ≤ opNorm P * opNorm Q * opNorm R := by
    intro P Q R
    refine le_trans (opN_mul _ _) ?_
    exact mul_le_mul_of_nonneg_right (opN_mul _ _) (opN_nonneg _)
  have hX := opN_nonneg X
  have hk := opN_nonneg k
  calc opNorm ((X * k * X - X * X * k) - (k * X * X - X * k * X))
      ≤ (opNorm (X * k * X) + opNorm (X * X * k)) + (opNorm (k * X * X) + opNorm (X * k * X)) :=
        le_trans (opN_sub _ _) (add_le_add (opN_sub _ _) (opN_sub _ _))
    _ ≤ (opNorm X * opNorm k * opNorm X + opNorm X * opNorm X * opNorm k) +
        (opNorm k * opNorm X * opNorm X + opNorm X * opNorm k * opNorm X) := by
        gcongr <;> exact h1 _ _ _
    _ = 4 * opNorm X ^ 2 * opNorm k := by ring

lemma dc_add (X k1 k2 : Matrix κ κ ℂ) : dc X (k1 + k2) = dc X k1 + dc X k2 := by
  unfold dc; noncomm_ring

lemma dc_smul (X k : Matrix κ κ ℂ) (c : ℂ) : dc X (c • k) = c • dc X k := by
  unfold dc
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma dc_sum {β : Type*} (X : Matrix κ κ ℂ) (s : Finset β) (k : β → Matrix κ κ ℂ) :
    dc X (∑ i ∈ s, k i) = ∑ i ∈ s, dc X (k i) := by
  induction s using Finset.induction_on with
  | empty => simp [dc]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dc_add, ih]

lemma dc_local (AZ AR k : Matrix κ κ ℂ) (h1 : k * AR = AR * k) (h2 : AZ * AR = AR * AZ) :
    dc (AZ + AR) k = dc AZ k := by
  unfold dc
  have e1 : k * (AZ + AR) - (AZ + AR) * k = k * AZ - AZ * k := by
    rw [Matrix.mul_add, Matrix.add_mul, h1]; abel
  have e2 : AR * (k * AZ - AZ * k) = (k * AZ - AZ * k) * AR := by
    have a1 : AR * (k * AZ) = (k * AZ) * AR := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
    have a2 : AR * (AZ * k) = (AZ * k) * AR := by
      rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, a1, a2]
  rw [e1, Matrix.add_mul, Matrix.mul_add, e2]
  abel

end Norms

lemma prodOp_one : prodOp (fun i => (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℂ)) = (1 : Op dims) := by
  ext x y
  simp only [prodOp, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy, if_neg]
    intro h; apply hxy; funext j; exact h j (Finset.mem_univ j)

lemma sector_sum (e : RefVecs dims) (C : Finset ι) :
    ∑ S ∈ C.powerset, sectorProj e C S = 1 := by
  rw [← prodOp_one]
  ext x y
  simp only [Matrix.sum_apply, sectorProj, prodOp]
  have key : ∀ S ∈ C.powerset, ∏ i, (if i ∈ S then Qloc (e i) else if i ∈ C then Ploc (e i) else 1) (x i) (y i) =
      (∏ i ∈ S, Qloc (e i) (x i) (y i)) * (∏ i ∈ C \ S, Ploc (e i) (x i) (y i)) *
        ∏ i ∈ Cᶜ, (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (x i) (y i) := by
    intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp hS
    rw [← Finset.prod_compl_mul_prod C, mul_comm]
    congr 1
    · rw [← Finset.prod_sdiff hSC, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl (fun i hi => ?_); rw [if_pos hi]
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have h1 : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have h2 : i ∈ C := (Finset.mem_sdiff.mp hi).1
        rw [if_neg h1, if_pos h2]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have h2 : i ∉ C := Finset.mem_compl.mp hi
      have h1 : i ∉ S := fun h => h2 (hSC h)
      rw [if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
  have hadd := Finset.prod_add (fun i => Qloc (e i) (x i) (y i)) (fun i => Ploc (e i) (x i) (y i)) C
  rw [← hadd]
  rw [← Finset.prod_compl_mul_prod C, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [Qloc, Matrix.sub_apply]
  ring

/-- Sum of sector projections over a family of subsets. -/
noncomputable def secF (e : RefVecs dims) (C : Finset ι) (F : Finset (Finset ι)) : Op dims :=
  ∑ S ∈ F, sectorProj e C S

lemma secF_herm (e : RefVecs dims) (C : Finset ι) (F : Finset (Finset ι)) : (secF e C F)ᴴ = secF e C F := by
  unfold secF; rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl (fun S _ => sector_herm e C S)

lemma secF_mul (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F F' : Finset (Finset ι))
    (hF : F ⊆ C.powerset) (hF' : F' ⊆ C.powerset) :
    secF e C F * secF e C F' = secF e C (F ∩ F') := by
  unfold secF
  rw [Finset.sum_mul]
  have : ∀ S ∈ F, sectorProj e C S * ∑ T ∈ F', sectorProj e C T =
      if S ∈ F' then sectorProj e C S else 0 := by
    intro S hS
    have hSC : S ⊆ C := Finset.mem_powerset.mp (hF hS)
    rw [Finset.mul_sum]
    split_ifs with hSF'
    · rw [Finset.sum_eq_single S]
      · rw [sector_mul e he C S S hSC hSC, if_pos rfl]
      · intro T hT hne
        rw [sector_mul e he C S T hSC (Finset.mem_powerset.mp (hF' hT)), if_neg (Ne.symm hne)]
      · intro h; exact absurd hSF' h
    · apply Finset.sum_eq_zero
      intro T hT
      rw [sector_mul e he C S T hSC (Finset.mem_powerset.mp (hF' hT)), if_neg]
      intro h; exact hSF' (h ▸ hT)
  rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]

lemma secF_proj (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F : Finset (Finset ι))
    (hF : F ⊆ C.powerset) : IsOrthProj (secF e C F) :=
  ⟨secF_herm e C F, by rw [secF_mul e he C F F hF hF, Finset.inter_self]⟩

lemma piLe_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) :
    piLe e C m = secF e C (C.powerset.filter fun S => S.card ≤ m) := rfl

lemma piGt_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) :
    piGt e C m = secF e C (C.powerset.filter fun S => ¬ S.card ≤ m) := by
  unfold piGt
  rw [piLe_eq, ← sector_sum e C]
  unfold secF
  rw [← Finset.sum_filter_add_sum_filter_not C.powerset (fun S => S.card ≤ m)]
  abel

lemma sector_mul_Q' (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (k : ι) (hk : k ∈ C) (hkS : k ∈ S) :
    sectorProj e C S * Qproj e k = sectorProj e C S := by
  rw [sector_mul_Q e he C S k hk, if_pos hkS]

lemma P_mul_sector (e : RefVecs dims) (he : e.IsUnit) (C T : Finset ι) (k : ι) (hk : k ∈ C) (hkT : k ∉ T) :
    Pproj e k * sectorProj e C T = sectorProj e C T := by
  have h1 : Qproj e k * sectorProj e C T = 0 := by rw [Q_mul_sector e he C T k hk, if_neg hkT]
  have h2 : Pproj e k = 1 - Qproj e k := by rw [← P_add_Q e k]; abel
  rw [h2, Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]

lemma Q_mul_sector' (e : RefVecs dims) (he : e.IsUnit) (C T : Finset ι) (k : ι) (hk : k ∈ C) (hkT : k ∈ T) :
    Qproj e k * sectorProj e C T = sectorProj e C T := by
  rw [Q_mul_sector e he C T k hk, if_pos hkT]

lemma sector_mul_P (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (k : ι) (hk : k ∈ C) (hkS : k ∉ S) :
    sectorProj e C S * Pproj e k = sectorProj e C S := by
  have h1 : sectorProj e C S * Qproj e k = 0 := by rw [sector_mul_Q e he C S k hk, if_neg hkS]
  have h2 : Pproj e k = 1 - Qproj e k := by rw [← P_add_Q e k]; abel
  rw [h2, Matrix.mul_sub, Matrix.mul_one, h1, sub_zero]

lemma QP_zero (e : RefVecs dims) (he : e.IsUnit) (k : ι) : Qproj e k * Pproj e k = 0 := by
  unfold Qproj Pproj
  rw [siteOp_mul', Qloc_mul_Ploc _ (he k)]
  ext x y; simp [siteOp]

lemma PQ_zero (e : RefVecs dims) (he : e.IsUnit) (k : ι) : Pproj e k * Qproj e k = 0 := by
  unfold Qproj Pproj
  rw [siteOp_mul', Ploc_mul_Qloc _ (he k)]
  ext x y; simp [siteOp]

lemma sandwich (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (O : Op dims) (Z : Finset ι)
    (hO : IsSupportedOn O Z) (S T : Finset ι) (k : ι) (hk : k ∈ C) (hkZ : k ∉ Z)
    (hST : (k ∈ S ∧ k ∉ T) ∨ (k ∉ S ∧ k ∈ T)) :
    sectorProj e C S * O * sectorProj e C T = 0 := by
  have hQ : O * Qproj e k = Qproj e k * O := supported_comm O Z hO k hkZ _
  have hP : O * Pproj e k = Pproj e k * O := supported_comm O Z hO k hkZ _
  rcases hST with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← sector_mul_Q' e he C S k hk h1, ← P_mul_sector e he C T k hk h2]
    calc sectorProj e C S * Qproj e k * O * (Pproj e k * sectorProj e C T)
        = sectorProj e C S * (Qproj e k * O) * Pproj e k * sectorProj e C T := by
          simp only [Matrix.mul_assoc]
      _ = sectorProj e C S * O * (Qproj e k * Pproj e k) * sectorProj e C T := by
          rw [← hQ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [QP_zero e he k]; simp
  · rw [← sector_mul_P e he C S k hk h1, ← Q_mul_sector' e he C T k hk h2]
    calc sectorProj e C S * Pproj e k * O * (Qproj e k * sectorProj e C T)
        = sectorProj e C S * (Pproj e k * O) * Qproj e k * sectorProj e C T := by
          simp only [Matrix.mul_assoc]
      _ = sectorProj e C S * O * (Pproj e k * Qproj e k) * sectorProj e C T := by
          rw [← hP]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [PQ_zero e he k]; simp

lemma loc_op (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (O : Op dims) (Z : Finset ι)
    (hO : IsSupportedOn O Z) (hZ : Z.card ≤ 2) (m : ℕ) :
    piGt e C (m + 2) * O * piLe e C m = 0 := by
  rw [piGt_eq, piLe_eq]
  unfold secF
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS hT
  -- find k ∈ S \ T outside Z
  have hcard : Z.card < (S \ T).card := by
    have h1 : S.card ≤ (S \ T).card + T.card := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := T)
      omega
    omega
  have : ¬ (S \ T) ⊆ Z := fun h => absurd (Finset.card_le_card h) (by omega)
  rw [Finset.not_subset] at this
  obtain ⟨k, hk1, hk2⟩ := this
  have hkS := (Finset.mem_sdiff.mp hk1).1
  have hkT := (Finset.mem_sdiff.mp hk1).2
  exact sandwich e he C O Z hO S T k (hS.1 hkS) hk2 (Or.inl ⟨hkS, hkT⟩)

lemma gt_le_zero (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m m' : ℕ) (h : m ≤ m') :
    piGt e C m' * piLe e C m = 0 := by
  rw [piGt_eq, piLe_eq, secF_mul e he C _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
  have : (C.powerset.filter fun S => ¬ S.card ≤ m') ∩ (C.powerset.filter fun S => S.card ≤ m) = ∅ := by
    ext S; simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
    intro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
  rw [this]; unfold secF; simp

lemma le_add_gt (e : RefVecs dims) (C : Finset ι) (m : ℕ) : piLe e C m + piGt e C m = 1 := by
  unfold piGt; abel

/-- `v` has at most `m` deviations in `C`. -/
def SuppLe (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) : Prop := piGt e C m *ᵥ v = 0

lemma suppLe_eq (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) (hv : SuppLe e C m v) :
    piLe e C m *ᵥ v = v := by
  have h := congrArg (fun M => M *ᵥ v) (le_add_gt e C m)
  simp only [Matrix.add_mulVec, Matrix.one_mulVec] at h
  unfold SuppLe at hv
  rw [hv, add_zero] at h
  exact h

lemma suppLe_mono (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m m' : ℕ) (h : m ≤ m')
    (v : Cfg dims → ℂ) (hv : SuppLe e C m v) : SuppLe e C m' v := by
  unfold SuppLe
  rw [← suppLe_eq e C m v hv, Matrix.mulVec_mulVec, gt_le_zero e he C m m' h, Matrix.zero_mulVec]

lemma suppLe_add (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v w : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (hw : SuppLe e C m w) : SuppLe e C m (v + w) := by
  unfold SuppLe at *; rw [Matrix.mulVec_add, hv, hw, add_zero]

lemma suppLe_sub (e : RefVecs dims) (C : Finset ι) (m : ℕ) (v w : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (hw : SuppLe e C m w) : SuppLe e C m (v - w) := by
  unfold SuppLe at *; rw [Matrix.mulVec_sub, hv, hw, sub_zero]

lemma suppLe_smul (e : RefVecs dims) (C : Finset ι) (m : ℕ) (c : ℂ) (v : Cfg dims → ℂ)
    (hv : SuppLe e C m v) : SuppLe e C m (c • v) := by
  unfold SuppLe at *; rw [Matrix.mulVec_smul, hv, smul_zero]

lemma suppLe_piLe (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (m : ℕ) (v : Cfg dims → ℂ) :
    SuppLe e C m (piLe e C m *ᵥ v) := by
  unfold SuppLe; rw [Matrix.mulVec_mulVec, gt_le_zero e he C m m le_rfl, Matrix.zero_mulVec]

lemma loc_ham (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (h : TwoLocal dims) (hh : h.IsValid)
    (E : ℝ) (m : ℕ) : piGt e C (m + 2) * (h.ham - (E : ℂ) • 1) * piLe e C m = 0 := by
  obtain ⟨hk1, _, hk2, _⟩ := hh
  unfold TwoLocal.ham
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, gt_le_zero e he C m (m + 2) (by omega), smul_zero,
    sub_zero]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ i, piGt e C (m + 2) * h.h1 i * piLe e C m = 0 :=
    Finset.sum_eq_zero (fun i _ => loc_op e he C _ {i} (hk1 i).2 (by simp) m)
  have h2 : ∑ i, piGt e C (m + 2) * (∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j) * piLe e C m = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
    exact loc_op e he C _ {i, j} (hk2 i j hij).2 (Finset.card_le_two) m
  rw [h1, h2, smul_zero, add_zero]

lemma suppLe_K (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (h : TwoLocal dims) (hh : h.IsValid)
    (E : ℝ) (m : ℕ) (v : Cfg dims → ℂ) (hv : SuppLe e C m v) :
    SuppLe e C (m + 2) ((h.ham - (E : ℂ) • 1) *ᵥ v) := by
  unfold SuppLe
  rw [← suppLe_eq e C m v hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, loc_ham e he C h hh E m,
    Matrix.zero_mulVec]

/-- Chebyshev polynomials of the first kind, as functions. -/
noncomputable def cheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | (n + 2), y => 2 * y * cheb (n + 1) y - cheb n y

lemma cheb_cos (n : ℕ) (φ : ℝ) : cheb n (Real.cos φ) = Real.cos (n * φ) := by
  have key : ∀ n, cheb n (Real.cos φ) = Real.cos (n * φ) ∧
      cheb (n + 1) (Real.cos φ) = Real.cos ((n + 1 : ℕ) * φ) := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * Real.cos φ * cheb (k + 1) (Real.cos φ) - cheb k (Real.cos φ) = _
      rw [ih.1, ih.2]
      have e1 : ((k + 1 + 1 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have e2 : (k : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [e1, e2, Real.cos_add, Real.cos_sub]
      ring
  exact (key n).1

lemma cheb_abs_le (n : ℕ) (y : ℝ) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) : |cheb n y| ≤ 1 := by
  rw [← Real.cos_arccos hy1 hy2, cheb_cos]
  exact Real.abs_cos_le_one _

lemma cheb_z (n : ℕ) (z : ℝ) (hz : z ≠ 0) : cheb n ((z + z⁻¹) / 2) = (z ^ n + z⁻¹ ^ n) / 2 := by
  have key : ∀ n, cheb n ((z + z⁻¹) / 2) = (z ^ n + z⁻¹ ^ n) / 2 ∧
      cheb (n + 1) ((z + z⁻¹) / 2) = (z ^ (n + 1) + z⁻¹ ^ (n + 1)) / 2 := by
    intro n
    induction n with
    | zero => simp [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show 2 * ((z + z⁻¹) / 2) * cheb (k + 1) ((z + z⁻¹) / 2) - cheb k ((z + z⁻¹) / 2) = _
      rw [ih.1, ih.2]
      have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      linear_combination ((z⁻¹ ^ k + z ^ k) / 2) * hzw
  exact (key n).1

/-- Matrix Chebyshev recursion. -/
noncomputable def chebM {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) : ℕ → Matrix κ κ ℂ
  | 0 => 1
  | 1 => L
  | (n + 2) => (2 : ℂ) • (L * chebM L (n + 1)) - chebM L n

lemma chebM_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (d : κ → ℝ) (n : ℕ) :
    chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) n =
      U * Matrix.diagonal (fun a => ((cheb n (d a) : ℝ) : ℂ)) * Uᴴ := by
  have key : ∀ n, chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) n =
      U * Matrix.diagonal (fun a => ((cheb n (d a) : ℝ) : ℂ)) * Uᴴ ∧
      chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) (n + 1) =
      U * Matrix.diagonal (fun a => ((cheb (n + 1) (d a) : ℝ) : ℂ)) * Uᴴ := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show (1 : Matrix κ κ ℂ) = _
        simp only [cheb, Complex.ofReal_one]
        rw [Matrix.diagonal_one, Matrix.mul_one, hU']
      · show U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ = _
        simp only [cheb]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (2 : ℂ) • ((U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) *
        chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) (k + 1)) -
        chebM (U * Matrix.diagonal (fun a => ((d a : ℝ) : ℂ)) * Uᴴ) k = _
      rw [ih.1, ih.2, diag_mul_diag U hU]
      have e : ∀ (f g : κ → ℂ), (2 : ℂ) • (U * Matrix.diagonal f * Uᴴ) - U * Matrix.diagonal g * Uᴴ =
          U * Matrix.diagonal (fun a => 2 * f a - g a) * Uᴴ := by
        intro f g
        have hd : (Matrix.diagonal fun a => 2 * f a - g a) = (2 : ℂ) • Matrix.diagonal f - Matrix.diagonal g := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [e]
      congr 2
      funext a
      simp only [cheb]
      push_cast
      ring
  exact (key n).1

lemma log_ratio_ge (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : 2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := s) (abs_lt.mpr ⟨by linarith, h1⟩)
  have := le_hasSum hs 0 (fun j _ => by positivity)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

lemma exp_le_zpow (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) (r : ℕ) :
    Real.exp (2 * r * s) ≤ ((1 + s) / (1 - s)) ^ r := by
  have hz : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
  have h2 : Real.exp (2 * s) ≤ (1 + s) / (1 - s) := by
    rw [← Real.exp_log hz]; exact Real.exp_le_exp.mpr (log_ratio_ge s h0 h1)
  calc Real.exp (2 * r * s) = Real.exp (2 * s) ^ r := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ((1 + s) / (1 - s)) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le h2 r

lemma chebM_supp (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (L : Op dims)
    (hL : ∀ m v, SuppLe e C m v → SuppLe e C (m + 2) (L *ᵥ v)) (m : ℕ) (v : Cfg dims → ℂ)
    (hv : SuppLe e C m v) (n : ℕ) : SuppLe e C (m + 2 * n) (chebM L n *ᵥ v) := by
  have key : ∀ n, SuppLe e C (m + 2 * n) (chebM L n *ᵥ v) ∧
      SuppLe e C (m + 2 * (n + 1)) (chebM L (n + 1) *ᵥ v) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show SuppLe e C (m + 2 * 0) ((1 : Op dims) *ᵥ v)
        rw [Matrix.one_mulVec]; simpa using hv
      · show SuppLe e C (m + 2 * (0 + 1)) (L *ᵥ v)
        simpa using hL m v hv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show SuppLe e C (m + 2 * (k + 1 + 1)) (((2 : ℂ) • (L * chebM L (k + 1)) - chebM L k) *ᵥ v)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      apply suppLe_sub
      · apply suppLe_smul
        have := hL _ _ ih.2
        rwa [show m + 2 * (k + 1) + 2 = m + 2 * (k + 1 + 1) by ring] at this
      · exact suppLe_mono e he C _ _ (by omega) _ ih.1
  exact (key n).1

lemma nsq_U_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (x : κ → ℂ) : nsq (U *ᵥ x) = nsq x := by
  have := nsq_unitary Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU) x
  rwa [Matrix.conjTranspose_conjTranspose] at this

lemma spec_bound {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (f : κ → ℝ) (η : κ → ℂ) (B : ℝ) (hB : ∀ a, (Uᴴ *ᵥ η) a ≠ 0 → |f a| ≤ B) :
    nsq ((U * Matrix.diagonal (fun a => ((f a : ℝ) : ℂ)) * Uᴴ) *ᵥ η) ≤ B ^ 2 * nsq η := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nsq_U_mulVec U hU, ← nsq_unitary U hU' η]
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
  by_cases ha : (Uᴴ *ᵥ η) a = 0
  · rw [ha]; simp
  · have h1 := hB a ha
    have h2 : f a * f a ≤ B ^ 2 := by
      have := abs_le.mp h1
      nlinarith [abs_nonneg (f a)]
    exact mul_le_mul_of_nonneg_right h2 (Complex.normSq_nonneg _)

section Eig

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma nsq_uvec {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (a : κ) : nsq (uvec hM a) = 1 := by
  unfold uvec
  rw [nsq_U_mulVec _ (star_mul_U hM)]
  unfold nsq
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma nsq_zero_imp (w : κ → ℂ) (h : nsq w = 0) : w = 0 := by
  unfold nsq at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (w j))).mp h i
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

lemma eig_dich (H : Matrix κ κ ℂ) (Ω : κ → ℂ) (E Δ : ℝ) (hΩ : IsGappedGroundState H Ω E Δ) (hΔ : 0 < Δ)
    (hKH : (H - (E : ℂ) • 1).IsHermitian) (a : κ) :
    Δ ≤ hKH.eigenvalues a ∨ ∀ η, cip Ω η = 0 → cip (uvec hKH a) η = 0 := by
  obtain ⟨hΩn, hΩe, hgap⟩ := hΩ
  set K := H - (E : ℂ) • 1 with hK
  set u := uvec hKH a with hu
  set la := hKH.eigenvalues a with hla
  have hKu : K *ᵥ u = ((la : ℝ) : ℂ) • u := M_uvec hKH a
  have hnu : nsq u = 1 := nsq_uvec hKH a
  have hKΩ : K *ᵥ Ω = 0 := by
    rw [hK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hΩe, sub_self]
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  set c := cip Ω u with hc
  have h1 : (la : ℂ) * c = 0 := by
    have e1 : cip Ω (K *ᵥ u) = (la : ℂ) * c := by rw [hKu, cip_smul_right]
    have e2 : cip Ω (K *ᵥ u) = 0 := by rw [cip_mulVec, hKH.eq, hKΩ]; simp [cip]
    rw [← e1, e2]
  by_cases hc0 : c = 0
  · left
    have hg := hgap u hc0
    rw [vnorm_sq_nsq, hnu, mul_one] at hg
    have : (expect K u).re = la := by
      unfold expect; rw [← cip_eq_inner, hKu, cip_smul_right, cip_self, hnu]; simp
    rw [← this]; exact hg
  · right
    have hla0 : (la : ℂ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hc0
    set w := u - c • Ω with hw
    have hwΩ : cip Ω w = 0 := by
      rw [hw, cip_sub_right, cip_smul_right, cip_self, hnΩ]; simp [hc]
    have hKw : K *ᵥ w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hKΩ, smul_zero, sub_zero, hKu, hla0, zero_smul]
    have hg := hgap w hwΩ
    have : (expect K w).re = 0 := by
      unfold expect; rw [← cip_eq_inner, hKw]; simp [cip]
    rw [this, vnorm_sq_nsq] at hg
    have hnw : nsq w = 0 := by
      have := nsq_nonneg w
      nlinarith
    have hw0 : w = 0 := nsq_zero_imp w hnw
    have hu' : u = c • Ω := by
      have := congrArg (fun x => x + c • Ω) hw0
      simp only [hw, sub_add_cancel, zero_add] at this
      exact this
    intro η hη
    rw [hu', cip_smul_left, hη, mul_zero]

lemma eig_le (H : Matrix κ κ ℂ) (Ω : κ → ℂ) (E Δ : ℝ) (hΩ : IsGappedGroundState H Ω E Δ)
    (hKH : (H - (E : ℂ) • 1).IsHermitian) (a : κ) :
    hKH.eigenvalues a ≤ 2 * opNorm H := by
  obtain ⟨hΩn, hΩe, _⟩ := hΩ
  set u := uvec hKH a with hu
  have hKu : (H - (E : ℂ) • 1) *ᵥ u = ((hKH.eigenvalues a : ℝ) : ℂ) • u := M_uvec hKH a
  have hnu : nsq u = 1 := nsq_uvec hKH a
  have hvu : vnorm u = 1 := by rw [vnorm_eq_sqrt, hnu, Real.sqrt_one]
  have e1 : (cip u ((H - (E : ℂ) • 1) *ᵥ u)).re = hKH.eigenvalues a := by
    rw [hKu, cip_smul_right, cip_self, hnu]; simp
  have e2 : (cip u ((H - (E : ℂ) • 1) *ᵥ u)).re = (cip u (H *ᵥ u)).re - E := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, cip_sub_right, cip_smul_right,
      cip_self, hnu]; simp
  have b1 : (cip u (H *ᵥ u)).re ≤ opNorm H := by
    refine le_trans (Complex.re_le_norm _) (le_trans (norm_cip_le' _ _) ?_)
    rw [hvu, one_mul]
    refine le_trans (vnorm_mulVec_le' _ _) ?_
    rw [hvu, mul_one]
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hΩn]; norm_num
  have b2 : -opNorm H ≤ E := by
    have eE : (cip Ω (H *ᵥ Ω)).re = E := by
      rw [hΩe, cip_smul_right, cip_self, hnΩ]; simp
    have : ‖cip Ω (H *ᵥ Ω)‖ ≤ opNorm H := by
      refine le_trans (norm_cip_le' _ _) ?_
      rw [hΩn, one_mul]
      refine le_trans (vnorm_mulVec_le' _ _) ?_
      rw [hΩn, mul_one]
    have := Complex.abs_re_le_norm (cip Ω (H *ᵥ Ω))
    rw [eE] at this
    have := abs_le.mp (le_trans this (by assumption))
    linarith
  linarith

end Eig

lemma ham_norm {D ℓ d : ℕ} (bc : BC) (α J μ0 gbar : ℝ) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0)
    (h : TwoLocal (microDims D ℓ d)) (hkac : KacPairBound bc α J μ0 h)
    (hloc : LocalEnergyBound bc α J μ0 gbar h) :
    opNorm h.ham ≤ (nSites D ℓ : ℝ) * gbar := by
  have hrow : ∀ i, opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ gbar := by
    intro i
    have hs : ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤ J * kacRowSum bc α μ0 i := by
      unfold kacRowSum
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hij : i ≠ j := Ne.symm (Finset.mem_filter.mp hj).2
      refine le_trans (hkac i j hij) (le_of_eq ?_)
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      ring
    have := hloc i i
    linarith
  unfold TwoLocal.ham
  refine le_trans (opN_add _ _) ?_
  rw [opN_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hhalf]
  have h1 := opN_sum Finset.univ h.h1
  have h2 : opNorm (∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), h.h2 i j) ≤
      ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) :=
    le_trans (opN_sum _ _) (Finset.sum_le_sum (fun i _ => opN_sum _ _))
  have h3 : 0 ≤ ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => opN_nonneg _))
  have h4 : ∑ i, opNorm (h.h1 i) + ∑ i, ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j) ≤
      (nSites D ℓ : ℝ) * gbar := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i, (opNorm (h.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (h.h2 i j))
        ≤ ∑ _i : Site D ℓ, gbar := Finset.sum_le_sum (fun i _ => hrow i)
      _ = (nSites D ℓ : ℝ) * gbar := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        simp [nSites, Fintype.card_fin]
  nlinarith

lemma sector_proj (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (hS : S ⊆ C) :
    IsOrthProj (sectorProj e C S) :=
  ⟨sector_herm e C S, by rw [sector_mul e he C S S hS hS, if_pos rfl]⟩

lemma devNum_sector (e : RefVecs dims) (he : e.IsUnit) (C S : Finset ι) (hS : S ⊆ C) :
    devNum e C * sectorProj e C S = (S.card : ℂ) • sectorProj e C S := by
  unfold devNum
  rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun i hi => Q_mul_sector e he C S i hi)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma cip_secF (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (F : Finset (Finset ι))
    (hF : F ⊆ C.powerset) (v : Cfg dims → ℂ) :
    nsq (secF e C F *ᵥ v) = ∑ S ∈ F, nsq (sectorProj e C S *ᵥ v) := by
  have h1 := cip_proj _ (secF_proj e he C F hF) v
  have h2 : cip v (secF e C F *ᵥ v) = ∑ S ∈ F, cip v (sectorProj e C S *ᵥ v) := by
    unfold secF
    rw [Matrix.sum_mulVec]
    unfold cip
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  rw [← h3]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [cip_proj _ (sector_proj e he C S (Finset.mem_powerset.mp (hF hS)))]
  simp

lemma markov (e : RefVecs dims) (he : e.IsUnit) (C : Finset ι) (Ω : Cfg dims → ℂ) (m : ℕ) :
    ((m : ℝ) + 1) * nsq (piGt e C m *ᵥ Ω) ≤ (expect (devNum e C) Ω).re := by
  have hdev : devNum e C = ∑ S ∈ C.powerset, (S.card : ℂ) • sectorProj e C S := by
    conv_lhs => rw [← Matrix.mul_one (devNum e C), ← sector_sum e C]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S hS => devNum_sector e he C S (Finset.mem_powerset.mp hS))
  have hexp : (expect (devNum e C) Ω).re = ∑ S ∈ C.powerset, (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
    unfold expect
    rw [hdev, ← cip_eq_inner, Matrix.sum_mulVec]
    have : cip Ω (∑ S ∈ C.powerset, ((S.card : ℂ) • sectorProj e C S) *ᵥ Ω) =
        ∑ S ∈ C.powerset, cip Ω (((S.card : ℂ) • sectorProj e C S) *ᵥ Ω) := by
      unfold cip
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this, Complex.re_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Matrix.smul_mulVec, cip_smul_right,
      cip_proj _ (sector_proj e he C S (Finset.mem_powerset.mp hS))]
    simp
  rw [hexp, piGt_eq, cip_secF e he C _ (Finset.filter_subset _ _), Finset.mul_sum]
  calc ∑ S ∈ C.powerset.filter (fun S => ¬ S.card ≤ m), ((m : ℝ) + 1) * nsq (sectorProj e C S *ᵥ Ω)
      ≤ ∑ S ∈ C.powerset.filter (fun S => ¬ S.card ≤ m), (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have h1 : ¬ S.card ≤ m := (Finset.mem_filter.mp hS).2
        have h2 : (m : ℝ) + 1 ≤ S.card := by exact_mod_cast (by omega : m + 1 ≤ S.card)
        exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
    _ ≤ ∑ S ∈ C.powerset, (S.card : ℝ) * nsq (sectorProj e C S *ᵥ Ω) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S _ _
        exact mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)

lemma chebM_eigvec {κ : Type*} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) (v : κ → ℂ) (y : ℝ)
    (hv : L *ᵥ v = ((y : ℝ) : ℂ) • v) (n : ℕ) : chebM L n *ᵥ v = ((cheb n y : ℝ) : ℂ) • v := by
  have key : ∀ n, chebM L n *ᵥ v = ((cheb n y : ℝ) : ℂ) • v ∧
      chebM L (n + 1) *ᵥ v = ((cheb (n + 1) y : ℝ) : ℂ) • v := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show (1 : Matrix κ κ ℂ) *ᵥ v = _
        simp [cheb]
      · show L *ᵥ v = _
        simp only [cheb]; exact hv
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show ((2 : ℂ) • (L * chebM L (k + 1)) - chebM L k) *ᵥ v = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih.2, Matrix.mulVec_smul, hv, ih.1]
      simp only [cheb, smul_smul]
      rw [← sub_smul]
      congr 1
      push_cast
      ring
  exact (key n).1

lemma diag_comb {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a b : ℂ) (d1 d2 : κ → ℂ) :
    a • (U * Matrix.diagonal d1 * Uᴴ) + b • (U * Matrix.diagonal d2 * Uᴴ) =
      U * Matrix.diagonal (fun i => a * d1 i + b * d2 i) * Uᴴ := by
  have hd : (Matrix.diagonal fun i => a * d1 i + b * d2 i) = a • Matrix.diagonal d1 + b • Matrix.diagonal d2 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma diag_comb_sub {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a b : ℂ) (d1 d2 : κ → ℂ) :
    a • (U * Matrix.diagonal d1 * Uᴴ) - b • (U * Matrix.diagonal d2 * Uᴴ) =
      U * Matrix.diagonal (fun i => a * d1 i - b * d2 i) * Uᴴ := by
  have := diag_comb U a (-b) d1 d2
  rw [neg_smul, ← sub_eq_add_neg] at this
  rw [this]
  congr 2
  funext i
  ring

lemma diag_smul' {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) (a : ℂ) (d : κ → ℂ) :
    a • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun i => a * d i) * Uᴴ := by
  have := diag_comb U a 0 d d
  simp only [zero_smul, add_zero, zero_mul] at this
  exact this

end A4L5

set_option maxHeartbeats 8000000 in
open A4CL6 A4CL7 A4CL3 A4P6 A4L5 in
theorem solution (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) (C : Finset (Site D ℓ)) (r : ℕ) :
    let G : ℝ := 2 * gbar * nSites D ℓ
    let μC : ℝ := (expect (devNum e C) Ω).re
    let aC : ℕ := min C.card ⌊2 * μC⌋₊
    vnorm (piGt e C (aC + 2 * r) *ᵥ Ω) ≤ 2 * Real.exp (-(2 * r * Real.sqrt (Δ / G))) := by
  intro G μC aC
  obtain ⟨hh, hkac, hloc, hgap⟩ := hmic
  have heU : e.IsUnit := fun i => (he i).1
  have hnΩ : nsq Ω = 1 := by rw [← vnorm_sq_nsq, hgap.1]; norm_num
  set b := aC + 2 * r with hb
  -- contraction
  have hgtP : ∀ m, IsOrthProj (piGt e C m) := fun m => by
    rw [piGt_eq]; exact secF_proj e heU C _ (Finset.filter_subset _ _)
  have hleP : ∀ m, IsOrthProj (piLe e C m) := fun m => by
    rw [piLe_eq]; exact secF_proj e heU C _ (Finset.filter_subset _ _)
  have hpyth : ∀ m (v : Cfg (microDims D ℓ d) → ℂ),
      nsq v = nsq (piLe e C m *ᵥ v) + nsq (piGt e C m *ᵥ v) := by
    intro m v
    have hsplit : v = piLe e C m *ᵥ v + piGt e C m *ᵥ v := by
      rw [← Matrix.add_mulVec, le_add_gt, Matrix.one_mulVec]
    have hcross : cip (piLe e C m *ᵥ v) (piGt e C m *ᵥ v) = 0 := by
      rw [cip_mulVec, (hgtP m).1.eq, Matrix.mulVec_mulVec, gt_le_zero e heU C m m le_rfl,
        Matrix.zero_mulVec]
      simp [cip]
    have hcross' : cip (piGt e C m *ᵥ v) (piLe e C m *ᵥ v) = 0 := by rw [cip_swap, hcross, star_zero]
    rw [nsq_eq_re, nsq_eq_re, nsq_eq_re]
    conv_lhs => rw [hsplit]
    rw [cip_add_left', cip_add_right', cip_add_right', hcross, hcross']
    simp
  have hcontr : ∀ m (v : Cfg (microDims D ℓ d) → ℂ), nsq (piGt e C m *ᵥ v) ≤ nsq v := by
    intro m v; have := hpyth m v; have := nsq_nonneg (piLe e C m *ᵥ v); linarith
  have hvle1 : vnorm (piGt e C b *ᵥ Ω) ≤ 1 := by
    rw [vnorm_eq_sqrt]
    calc Real.sqrt (nsq (piGt e C b *ᵥ Ω)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [← hnΩ]; exact hcontr b Ω)
      _ = 1 := Real.sqrt_one
  -- trivial cases
  by_cases htriv : r = 0 ∨ G ≤ 0
  · have : Real.sqrt (Δ / G) * r = 0 := by
      rcases htriv with h0 | h0
      · rw [h0]; simp
      · rw [Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonneg_of_nonpos hΔ.le h0)]; simp
    have e1 : -(2 * (r : ℝ) * Real.sqrt (Δ / G)) = 0 := by linarith [this]
    rw [e1, Real.exp_zero]
    linarith
  push Not at htriv
  obtain ⟨hr0, hG0⟩ := htriv
  -- Step A: the low-deviation weight
  have hgt_half : nsq (piGt e C aC *ᵥ Ω) < 1 / 2 := by
    by_cases hcase : C.card ≤ ⌊2 * μC⌋₊
    · have haC : aC = C.card := min_eq_left hcase
      have : piGt e C aC = 0 := by
        rw [piGt_eq, haC]
        have : (C.powerset.filter fun S => ¬ S.card ≤ C.card) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and,
            not_not]
          intro hS; exact Finset.card_le_card hS
        rw [this]; unfold secF; simp
      rw [this, Matrix.zero_mulVec]
      have : nsq (0 : Cfg (microDims D ℓ d) → ℂ) = 0 := by simp [nsq]
      rw [this]; norm_num
    · push Not at hcase
      have haC : aC = ⌊2 * μC⌋₊ := min_eq_right hcase.le
      have hmk := markov e heU C Ω aC
      have hfl : 2 * μC < (aC : ℝ) + 1 := by rw [haC]; exact Nat.lt_floor_add_one _
      have hx := nsq_nonneg (piGt e C aC *ᵥ Ω)
      have hμ : (expect (devNum e C) Ω).re = μC := rfl
      rw [hμ] at hmk
      nlinarith
  set ψ := piLe e C aC *ᵥ Ω with hψ
  set p := nsq ψ with hp
  have hp1 : p + nsq (piGt e C aC *ᵥ Ω) = 1 := by rw [hp, hψ, ← hpyth aC Ω, hnΩ]
  have hphalf : 1 / 2 < p := by linarith
  have hψsupp : SuppLe e C aC ψ := suppLe_piLe e heU C aC Ω
  have hcipψ : cip Ω ψ = ((p : ℝ) : ℂ) := cip_proj _ (hleP aC) Ω
  set η := ψ - ((p : ℝ) : ℂ) • Ω with hη
  have hηΩ : cip Ω η = 0 := by
    rw [hη, cip_sub_right, cip_smul_right, cip_self, hnΩ, hcipψ]; simp
  have hnη : nsq η = p - p ^ 2 := by
    have hcipψ' : cip ψ Ω = ((p : ℝ) : ℂ) := by rw [cip_swap, hcipψ]; simp
    have h1 : cip η η = ((p - p ^ 2 : ℝ) : ℂ) := by
      rw [hη, cip_sub_left, cip_sub_right, cip_sub_right, cip_smul_left, cip_smul_left, cip_smul_right,
        cip_smul_right, hcipψ, hcipψ', cip_self, cip_self, hnΩ, ← hp]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [nsq_eq_re, h1, Complex.ofReal_re]
  -- Step C: the generic filtering argument
  have hgen : ∀ (M : Op (microDims D ℓ d)) (B : ℝ), 0 ≤ B → M *ᵥ Ω = Ω → SuppLe e C b (M *ᵥ ψ) →
      nsq (M *ᵥ η) ≤ B ^ 2 * nsq η → vnorm (piGt e C b *ᵥ Ω) ≤ B := by
    intro M B hB hMΩ hMsupp hMη
    have hψη : ψ = ((p : ℝ) : ℂ) • Ω + η := by rw [hη]; abel
    have hMψ : M *ᵥ ψ = ((p : ℝ) : ℂ) • Ω + M *ᵥ η := by
      conv_lhs => rw [hψη]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMΩ]
    have h0 : piGt e C b *ᵥ (M *ᵥ ψ) = 0 := hMsupp
    rw [hMψ, Matrix.mulVec_add, Matrix.mulVec_smul] at h0
    have h1 : ((p : ℝ) : ℂ) • (piGt e C b *ᵥ Ω) = -(piGt e C b *ᵥ (M *ᵥ η)) := eq_neg_of_add_eq_zero_left h0
    have h2 : p ^ 2 * nsq (piGt e C b *ᵥ Ω) ≤ B ^ 2 * (p - p ^ 2) := by
      have e1 : nsq (((p : ℝ) : ℂ) • (piGt e C b *ᵥ Ω)) = p ^ 2 * nsq (piGt e C b *ᵥ Ω) := by
        rw [nsq_smul, Complex.normSq_ofReal, sq]
      have e2 : nsq (-(piGt e C b *ᵥ (M *ᵥ η))) = nsq (piGt e C b *ᵥ (M *ᵥ η)) := by
        unfold nsq; simp [Complex.normSq_neg]
      rw [← e1, h1, e2, ← hnη]
      exact le_trans (hcontr b _) hMη
    have hp0 : 0 < p := by linarith
    have h3 : B ^ 2 * (p - p ^ 2) ≤ B ^ 2 * p ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B); nlinarith
    have h4 : nsq (piGt e C b *ᵥ Ω) ≤ B ^ 2 := by
      have : p ^ 2 * nsq (piGt e C b *ᵥ Ω) ≤ p ^ 2 * B ^ 2 := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    rw [vnorm_eq_sqrt]
    calc Real.sqrt (nsq (piGt e C b *ᵥ Ω)) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h4
      _ = B := Real.sqrt_sq hB
  -- Step D: spectral data of K = H - E
  obtain ⟨hk1, _, hk2, _⟩ := hh
  have hhamH : h.ham.IsHermitian := by
    show (h.ham)ᴴ = h.ham
    unfold TwoLocal.ham
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hk1 i).1.eq)
    · have : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [this]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      exact (hk2 i j (Ne.symm (Finset.mem_filter.mp hj).2)).1.eq
  set K : Op (microDims D ℓ d) := h.ham - (E : ℂ) • 1 with hK
  have hKH : K.IsHermitian := by
    show Kᴴ = K
    rw [hK, Matrix.conjTranspose_sub, hhamH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  set U := Umat hKH with hUdef
  set lam := hKH.eigenvalues with hlam
  have hspec : K = U * Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ)) * Uᴴ := spec_A hKH
  have hUU : Uᴴ * U = 1 := star_mul_U hKH
  have hUU' : U * Uᴴ = 1 := U_mul_star hKH
  have hKΩ : K *ᵥ Ω = 0 := by
    rw [hK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hgap.2.1, sub_self]
  have hexc : ∀ a, (Uᴴ *ᵥ η) a ≠ 0 → Δ ≤ lam a := by
    intro a ha
    rcases eig_dich h.ham Ω E Δ hgap hΔ hKH a with h1 | h1
    · exact h1
    · exfalso; apply ha; rw [Ustar_apply]; exact h1 η hηΩ
  have hupp : ∀ a, lam a ≤ G := by
    intro a
    have h1 := eig_le h.ham Ω E Δ hgap hKH a
    have h2 := ham_norm bc α J μ0 gbar hJ hμ0 h hkac hloc
    show lam a ≤ 2 * gbar * nSites D ℓ
    have : lam a ≤ 2 * opNorm h.ham := h1
    nlinarith
  have hKsupp : ∀ m v, SuppLe e C m v → SuppLe e C (m + 2) (K *ᵥ v) :=
    fun m v hv => suppLe_K e heU C h ⟨hk1, by assumption, hk2, by assumption⟩ E m v hv
  have hId : (1 : Op (microDims D ℓ d)) = U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * Uᴴ := by
    simp only [Complex.ofReal_one]; rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
  have hRHS0 : 0 ≤ 2 * Real.exp (-(2 * r * Real.sqrt (Δ / G))) := by positivity
  by_cases hΔG : G ≤ Δ
  · -- degree-one filter
    set M : Op (microDims D ℓ d) := 1 - ((1 / G : ℝ) : ℂ) • K with hM
    have hMdiag : M = U * Matrix.diagonal (fun a => ((1 - lam a / G : ℝ) : ℂ)) * Uᴴ := by
      rw [hM, hId, hspec, sub_eq_add_neg, ← neg_smul]
      rw [show U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * Uᴴ =
        (1 : ℂ) • (U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * Uᴴ) by rw [one_smul]]
      rw [diag_comb]
      congr 2
      funext a
      push_cast
      ring
    refine le_trans (hgen M 0 le_rfl ?_ ?_ ?_) hRHS0
    · rw [hM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hKΩ, smul_zero, sub_zero]
    · rw [hM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      apply suppLe_sub
      · exact suppLe_mono e heU C aC b (by omega) ψ hψsupp
      · apply suppLe_smul
        exact suppLe_mono e heU C (aC + 2) b (by omega) _ (hKsupp aC ψ hψsupp)
    · rw [hMdiag]
      have := spec_bound U hUU hUU' (fun a => 1 - lam a / G) η 0 (fun a ha => by
        have h1 := hexc a ha
        have h2 := hupp a
        have h3 : lam a = G := by linarith
        simp [h3, hG0.ne'])
      simpa using this
  · push Not at hΔG
    have hGΔ : 0 < G - Δ := by linarith
    set t := Δ / G with ht
    have ht0 : 0 < t := div_pos hΔ hG0
    have ht1 : t < 1 := by rw [ht, div_lt_one hG0]; exact hΔG
    set sq := Real.sqrt t with hsq
    have hs0 : 0 < sq := Real.sqrt_pos.mpr ht0
    have hs1 : sq < 1 := by
      rw [hsq, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt ht0.le ht1
    have hss : sq ^ 2 = t := Real.sq_sqrt ht0.le
    set lf : ℝ → ℝ := fun x => (G + Δ - 2 * x) / (G - Δ) with hlf
    set y0 := (G + Δ) / (G - Δ) with hy0
    set L : Op (microDims D ℓ d) :=
      ((1 / (G - Δ) : ℝ) : ℂ) • (((G + Δ : ℝ) : ℂ) • 1 - (2 : ℂ) • K) with hL
    have hLdiag : L = U * Matrix.diagonal (fun a => ((lf (lam a) : ℝ) : ℂ)) * Uᴴ := by
      rw [hL, hId, hspec, diag_comb_sub, diag_smul']
      congr 2
      funext a
      simp only [hlf]
      push_cast
      field_simp
    have hLΩ : L *ᵥ Ω = ((y0 : ℝ) : ℂ) • Ω := by
      rw [hL, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hKΩ, smul_zero, sub_zero, smul_smul, hy0]
      congr 1
      push_cast
      field_simp
    have hLsupp : ∀ m v, SuppLe e C m v → SuppLe e C (m + 2) (L *ᵥ v) := by
      intro m v hv
      rw [hL, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      apply suppLe_smul
      apply suppLe_sub
      · exact suppLe_smul e C _ _ _ (suppLe_mono e heU C m (m + 2) (by omega) v hv)
      · exact suppLe_smul e C _ _ _ (hKsupp m v hv)
    -- the Chebyshev normalization
    set z := (1 + sq) / (1 - sq) with hz
    have hz0 : 0 < z := div_pos (by linarith) (by linarith)
    have hy0z : y0 = (z + z⁻¹) / 2 := by
      rw [hy0, hz, inv_div]
      have h1 : (1 - sq) ≠ 0 := by linarith
      have h2 : (1 + sq) ≠ 0 := by linarith
      have hGt : G * t = Δ := by rw [ht]; field_simp
      rw [div_add_div _ _ h1 h2]
      rw [div_div, eq_div_iff (by positivity), div_mul_eq_mul_div, div_eq_iff hGΔ.ne']
      rw [← hGt, ← hss]
      ring
    set c0 := cheb r y0 with hc0
    have hc0eq : c0 = (z ^ r + z⁻¹ ^ r) / 2 := by rw [hc0, hy0z]; exact cheb_z r z hz0.ne'
    have hc0ge : Real.exp (2 * r * sq) / 2 ≤ c0 := by
      rw [hc0eq]
      have h1 := exp_le_zpow sq hs0.le hs1 r
      have h2 : 0 ≤ z⁻¹ ^ r := by positivity
      linarith
    have hc0pos : 0 < c0 := lt_of_lt_of_le (by positivity) hc0ge
    have hfinal : 1 / c0 ≤ 2 * Real.exp (-(2 * r * Real.sqrt (Δ / G))) := by
      rw [← ht, ← hsq, Real.exp_neg, div_le_iff₀ hc0pos]
      have hE := Real.exp_pos (2 * r * sq)
      rw [show 2 * (Real.exp (2 * r * sq))⁻¹ * c0 = 2 * c0 / Real.exp (2 * r * sq) by field_simp]
      rw [le_div_iff₀ hE]
      linarith
    set M : Op (microDims D ℓ d) := ((1 / c0 : ℝ) : ℂ) • chebM L r with hM
    refine le_trans (hgen M (1 / c0) (by positivity) ?_ ?_ ?_) hfinal
    · rw [hM, Matrix.smul_mulVec, chebM_eigvec L Ω y0 hLΩ r, smul_smul, ← hc0]
      rw [show ((1 / c0 : ℝ) : ℂ) * ((c0 : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, one_div_mul_cancel hc0pos.ne', Complex.ofReal_one], one_smul]
    · rw [hM, Matrix.smul_mulVec]
      apply suppLe_smul
      exact chebM_supp e heU C L hLsupp aC ψ hψsupp r
    · have hMdiag : M = U * Matrix.diagonal (fun a => ((1 / c0 * cheb r (lf (lam a)) : ℝ) : ℂ)) * Uᴴ := by
        rw [hM, hLdiag, chebM_diag U hUU hUU' _ r, diag_smul']
        congr 2
        funext a
        push_cast
        ring
      rw [hMdiag]
      apply spec_bound U hUU hUU' _ η (1 / c0)
      intro a ha
      have h1 := hexc a ha
      have h2 := hupp a
      have hl1 : -1 ≤ lf (lam a) := by
        simp only [hlf]; rw [le_div_iff₀ hGΔ]; linarith
      have hl2 : lf (lam a) ≤ 1 := by
        simp only [hlf]; rw [div_le_iff₀ hGΔ]; linarith
      have hb := cheb_abs_le r (lf (lam a)) hl1 hl2
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c0)]
      calc 1 / c0 * |cheb r (lf (lam a))| ≤ 1 / c0 * 1 :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 1 / c0 := mul_one _
