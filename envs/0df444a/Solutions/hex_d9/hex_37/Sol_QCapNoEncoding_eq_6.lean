-- Prove2me | solution 1 for QCapNoEncoding.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T19:43:56.159841+00:00
-- url     : https://prove2.me/submissions/eaa68207-b828-407d-92b4-a32d9df72b54

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity
import Theorems.hex_77.hex_15.Thm_QCapNoEncoding_eq_5
import Theorems.hex_11.hex_f9.Thm_QCapNoEncoding_lemma_2
import Theorems.hex_52.hex_e9.Thm_QCapNoEncoding_coherentInfo_data_processing

open Matrix Filter Topology
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace Eq6Proof

/-! ## Section 1: Basic matrix, spectral, and entropy helpers -/

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact star_mul_self_nonneg _

private lemma posSemidef_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma real_smul_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • M).PosDef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma posDef_add_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hx)

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

private lemma spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hspec := hM.spectral_theorem
  ext i j
  have hij := congr_fun (congr_fun hspec i) j
  rw [hij]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, smul_eq_mul,
    Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma cfc_spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hcfc : cfc f M =
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues) *
        (star hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [hM.cfc_eq]; rfl
  ext i j
  have hij := congr_fun (congr_fun hcfc i) j
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
    vecMulVec_apply, smul_eq_mul, Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma eigenvector_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k l : ι) :
    star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma trace_cfc_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) := by
  rw [cfc_spectral_sum hM f, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, trace_proj, eigenvector_orthonormal hM k k]; simp

private lemma entropy_eq_sum_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy M = (∑ k : ι, Real.negMulLog (hM.eigenvalues k)) / Real.log 2 := by
  unfold entropy
  rw [trace_cfc_eq_sum hM Real.negMulLog, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma sum_eigenvalues_eq_trace_re {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ∑ k : ι, hM.eigenvalues k = M.trace.re := by
  rw [hM.trace_eq_sum_eigenvalues]; simp

private lemma cfc_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (∑ k ∈ s, (c k : ℂ) • proj (u k)) = ∑ k ∈ s, (f (c k) : ℂ) • proj (u k) := by
  set M : Matrix ι ι ℂ := ∑ k ∈ s, (c k : ℂ) • proj (u k)
  set N : Matrix ι ι ℂ := ∑ k ∈ s, (f (c k) : ℂ) • proj (u k)
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian (u k)).eq]
  have hPkM : ∀ k ∈ s, proj (u k) * M = (c k : ℂ) • proj (u k) := by
    intro k hk
    simp only [M, Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, proj_mul_proj, hu k hk k hk]; simp [proj]
    · intro l hl hlk
      rw [Matrix.mul_smul, proj_mul_proj, hu k hk l hl]; simp [Ne.symm hlk]
    · intro h; exact absurd hk h
  have hPrestM : (1 - ∑ k ∈ s, proj (u k)) * M = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : ∑ k ∈ s, proj (u k) * M = M := Finset.sum_congr rfl fun k hk => hPkM k hk
    rw [hsum, sub_self]
  let U : Matrix ι ι ℂ := hMH.eigenvectorUnitary
  have hU_mul_star : U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have heig : ∀ j : ι,
      cfc f M *ᵥ (hMH.eigenvectorBasis j).ofLp = N *ᵥ (hMH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hMH.eigenvectorBasis j).ofLp
    set lam : ℝ := hMH.eigenvalues j
    have hv_eig : M *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hMH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f M *ᵥ v = (f lam : ℂ) • v := by
      rw [cfc_spectral_sum hMH f, Matrix.sum_mulVec, Finset.sum_eq_single j]
      · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH j j]; simp [v, lam]
      · intro l _ hlj
        rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH l j]; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcfc_v]
    have hfk : ∀ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v) = (f (c k) : ℂ) • (proj (u k) *ᵥ v) := by
      intro k hk
      by_cases hPv : proj (u k) *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c k : ℂ) • (proj (u k) *ᵥ v) = (lam : ℂ) • (proj (u k) *ᵥ v) := by
          calc (c k : ℂ) • (proj (u k) *ᵥ v)
              = ((c k : ℂ) • proj (u k)) *ᵥ v := by rw [Matrix.smul_mulVec]
            _ = (proj (u k) * M) *ᵥ v := by rw [hPkM k hk]
            _ = proj (u k) *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = proj (u k) *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
            _ = (lam : ℂ) • (proj (u k) *ᵥ v) := by rw [Matrix.mulVec_smul]
        have hsub : ((c k : ℂ) - (lam : ℂ)) • (proj (u k) *ᵥ v) = 0 := by
          rw [sub_smul, hcl, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · rw [Complex.ofReal_injective (sub_eq_zero.mp h)]
        · exact absurd h hPv
    have hfrest : (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
      by_cases hPv : (1 - ∑ k ∈ s, proj (u k)) *ᵥ v = 0
      · simp [hPv]
      · have h0 : (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
          calc (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v)
              = (1 - ∑ k ∈ s, proj (u k)) *ᵥ ((lam : ℂ) • v) := by rw [Matrix.mulVec_smul]
            _ = (1 - ∑ k ∈ s, proj (u k)) *ᵥ (M *ᵥ v) := by rw [hv_eig]
            _ = ((1 - ∑ k ∈ s, proj (u k)) * M) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
            _ = 0 *ᵥ v := by rw [hPrestM]
            _ = 0 := Matrix.zero_mulVec v
        rcases smul_eq_zero.mp h0 with h | h
        · simp [Complex.ofReal_eq_zero.mp h, hf0]
        · exact absurd h hPv
    have hv_decomp : v = (∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, add_sub_cancel]
    calc (f lam : ℂ) • v
        = (f lam : ℂ) • ((∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [← hv_decomp]
      _ = (∑ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v)) +
            (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [smul_add, Finset.smul_sum]
      _ = (∑ k ∈ s, (f (c k) : ℂ) • (proj (u k) *ᵥ v)) + 0 := by
            rw [hfrest, Finset.sum_congr rfl hfk]
      _ = N *ᵥ v := by
            rw [add_zero, Matrix.sum_mulVec]
            refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec]
  have hmul : cfc f M * U = N * U := by
    ext i j
    have hj := congr_fun (heig j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hj
  calc cfc f M = cfc f M * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        rw [hU_mul_star, Matrix.mul_one]
    _ = (cfc f M * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [Matrix.mul_assoc]
    _ = (N * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = N * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [Matrix.mul_assoc]
    _ = N := by rw [hU_mul_star, Matrix.mul_one]

private lemma entropy_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0) :
    entropy (∑ k ∈ s, (c k : ℂ) • proj (u k)) =
      (∑ k ∈ s, Real.negMulLog (c k)) / Real.log 2 := by
  unfold entropy
  rw [cfc_of_orthonormal_expansion s c u hu Real.negMulLog Real.negMulLog_zero]
  rw [Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace =
      ((∑ k ∈ s, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hu k hk k hk]; simp
  rw [htr, Complex.ofReal_re]

private lemma entropy_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : 0 ≤ entropy ρ := by
  have hH := hρ.1.isHermitian
  rw [entropy_eq_sum_eigenvalues hH]
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (le_of_lt (Real.log_pos one_lt_two))
  have hnn : 0 ≤ hH.eigenvalues k := hρ.1.eigenvalues_nonneg k
  have hle1 : hH.eigenvalues k ≤ 1 := by
    have hsum : ∑ j : ι, hH.eigenvalues j = 1 := by
      rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ k)
  exact Real.negMulLog_nonneg hnn hle1

private lemma entropy_le_logb_card {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    entropy ρ ≤ Real.logb 2 (Fintype.card ι) := by
  have hH := hρ.1.isHermitian
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at htr; exact one_ne_zero htr
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ k : ι, hH.eigenvalues k = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun k : ι => hH.eigenvalues k)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
    (by simp [ne_of_gt hd_pos])
    (fun k _ => hρ.1.eigenvalues_nonneg k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
  have hmul : ∑ k : ι, Real.negMulLog (hH.eigenvalues k) ≤ Real.log (Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen (le_of_lt hd_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul] at h1
    have hrhs : (Fintype.card ι : ℝ) * Real.negMulLog (Fintype.card ι : ℝ)⁻¹ =
        Real.log (Fintype.card ι) := by
      simp only [Real.negMulLog, Real.log_inv]
      field_simp [ne_of_gt hd_pos]
    rwa [hrhs] at h1
  rw [entropy_eq_sum_eigenvalues hH, Real.logb]
  exact div_le_div_of_nonneg_right hmul (le_of_lt (Real.log_pos one_lt_two))

private lemma entropy_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy (Matrix.reindex e e M) = entropy M := by
  let u : ι → κ → ℂ := fun k x => (hM.eigenvectorBasis k).ofLp (e.symm x)
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp := by
      simp only [dotProduct, Pi.star_apply, u]
      exact Equiv.sum_comp e.symm (fun i => star ((hM.eigenvectorBasis k).ofLp i) *
        (hM.eigenvectorBasis l).ofLp i)
    rw [hdot, eigenvector_orthonormal hM k l]
  have hM_eq : Matrix.reindex e e M = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext x y
    have hspec := congr_fun (congr_fun (spectral_sum hM) (e.symm x)) (e.symm y)
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, u] using hspec
  rw [hM_eq, entropy_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu,
    entropy_eq_sum_eigenvalues hM]

private lemma entropy_conj_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    entropy (V * M * Vᴴ) = entropy M := by
  let u : ι → κ → ℂ := fun k => V *ᵥ (hM.eigenvectorBasis k).ofLp
  have hu : ∀ k ∈ (Finset.univ : Finset ι), ∀ l ∈ (Finset.univ : Finset ι),
      star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k _ l _
    have hdot : star (u k) ⬝ᵥ u l =
        star (hM.eigenvectorBasis k).ofLp ⬝ᵥ ((Vᴴ * V) *ᵥ (hM.eigenvectorBasis l).ofLp) := by
      simp only [u, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ x : κ, ∑ y : ι, ∑ z : ι,
            star (V x y) * star ((hM.eigenvectorBasis k).ofLp y) *
              (V x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ y : ι, ∑ x : κ, ∑ z : ι,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (V x y) * V x z * (hM.eigenvectorBasis l).ofLp z) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ y : ι, ∑ z : ι, ∑ x : κ,
            star ((hM.eigenvectorBasis k).ofLp y) *
              (star (V x y) * V x z * (hM.eigenvectorBasis l).ofLp z) :=
            Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hdot, hV, Matrix.one_mulVec, eigenvector_orthonormal hM k l]
  have hVM : V * M * Vᴴ = ∑ k : ι, (hM.eigenvalues k : ℂ) • proj (u k) := by
    ext x y
    conv_lhs => rw [spectral_sum hM]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      proj, vecMulVec_apply, u, mulVec, dotProduct, smul_eq_mul, star_sum, star_mul',
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ z : ι, ∑ i : ι, ∑ k : ι,
          V x k * ((hM.eigenvalues i : ℂ) * ((hM.eigenvectorBasis i).ofLp k *
            star ((hM.eigenvectorBasis i).ofLp z))) * star (V y z) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ i : ι, ∑ z : ι, ∑ k : ι,
          (hM.eigenvalues i : ℂ) * (V x k * (hM.eigenvectorBasis i).ofLp k *
            (star (V y z) * star ((hM.eigenvectorBasis i).ofLp z))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
            Finset.sum_congr rfl fun k _ => by ring
  rw [hVM, entropy_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu,
    entropy_eq_sum_eigenvalues hM]

private lemma entropy_tensorState {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : IsDensity A) (hB : IsDensity B) :
    entropy (tensorState A B) = entropy A + entropy B := by
  have hAH := hA.1.isHermitian
  have hBH := hB.1.isHermitian
  let u : α × β → α × β → ℂ := fun p q =>
    (hAH.eigenvectorBasis p.1).ofLp q.1 * (hBH.eigenvectorBasis p.2).ofLp q.2
  have hu : ∀ p ∈ (Finset.univ : Finset (α × β)), ∀ q ∈ (Finset.univ : Finset (α × β)),
      star (u p) ⬝ᵥ u q = if p = q then 1 else 0 := by
    intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _
    have hdot : star (u (i₁, j₁)) ⬝ᵥ u (i₂, j₂) =
        (star (hAH.eigenvectorBasis i₁).ofLp ⬝ᵥ (hAH.eigenvectorBasis i₂).ofLp) *
        (star (hBH.eigenvectorBasis j₁).ofLp ⬝ᵥ (hBH.eigenvectorBasis j₂).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, eigenvector_orthonormal hAH i₁ i₂, eigenvector_orthonormal hBH j₁ j₂]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  have hAB : tensorState A B =
      ∑ p : α × β, ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    have hA1 := congr_fun (congr_fun (spectral_sum hAH) x₁) x₂
    have hB1 := congr_fun (congr_fun (spectral_sum hBH) y₁) y₂
    simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul, smul_eq_mul, u, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hAB, entropy_of_orthonormal_expansion Finset.univ _ u hu, Fintype.sum_prod_type]
  have hmul : ∀ x y : ℝ, Real.negMulLog (x * y) = x * Real.negMulLog y + y * Real.negMulLog x := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp only [Real.negMulLog]; rw [Real.log_mul hx hy]; ring
  simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumA : ∑ i : α, hAH.eigenvalues i = 1 := by
    rw [sum_eigenvalues_eq_trace_re hAH, hA.2]; simp
  have hsumB : ∑ j : β, hBH.eigenvalues j = 1 := by
    rw [sum_eigenvalues_eq_trace_re hBH, hB.2]; simp
  rw [hsumA, hsumB]
  simp only [one_mul, add_div, entropy_eq_sum_eigenvalues hAH, entropy_eq_sum_eigenvalues hBH]
  ring


private lemma trace_ptraceLeft {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix (α × β) (α × β) ℂ) :
    (ptraceLeft M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, ptraceLeft, Fintype.sum_prod_type_right]


/-! ## Section 3: Data processing inequality for coherent information and Quantum Fano -/

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace :=
        Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma isChannel_posSemidef {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F)
    {X : Matrix a a ℂ} (hX : X.PosSemidef) : (F X).PosSemidef := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  rw [hA_eq]
  refine posSemidef_sum Finset.univ _ fun i _ => ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hX ⊢
  refine ⟨?_, fun v => ?_⟩
  · change (A i * X * (A i)ᴴ)ᴴ = A i * X * (A i)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX.1.eq, Matrix.mul_assoc]
  · have hdot : star v ⬝ᵥ ((A i * X * (A i)ᴴ) *ᵥ v) =
        star ((A i)ᴴ *ᵥ v) ⬝ᵥ (X *ᵥ ((A i)ᴴ *ᵥ v)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ x : b, ∑ y : b, ∑ p : a, ∑ q : a,
            star (v x) * (A i x q * X q p * star (A i y p) * v y)
          = ∑ x : b, ∑ q : a, ∑ y : b, ∑ p : a,
            star (v x) * (A i x q * X q p * star (A i y p) * v y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            trans ∑ y : b, ∑ q : a, ∑ p : a,
              star (v x) * (A i x q * X q p * star (A i y p) * v y)
            · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q : a, ∑ p : a, ∑ y : b, ∑ x : b,
            A i x q * star (v x) * (X q p * (star (A i y p) * v y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            trans ∑ x : b, ∑ p : a, ∑ y : b,
              star (v x) * (A i x q * X q p * star (A i y p) * v y)
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hdot]; exact hX.2 _

private lemma isChannel_idTensor {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) : IsChannel (idTensor r F) := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  refine ⟨k, fun i => Matrix.kroneckerMap (· * ·) (1 : Matrix r r ℂ) (A i), fun X => ?_, ?_⟩
  · ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    simp only [idTensor]
    change F (Matrix.of fun k l => X (r₁, k) (r₂, l)) b₁ b₂ = _
    rw [hA_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single r₂]
    · simp only [↓reduceIte, one_mul, star_one]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r' _ hr'; refine Finset.sum_eq_zero fun a₁ _ => by simp [Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ r₁) h
    · intro r' _ hr'; refine Finset.sum_eq_zero fun a₂ _ => by simp [Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ r₂) h
  · ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin k, ∑ r' : r, ∑ b' : b,
        star ((if r' = r₁ then (1 : ℂ) else 0) * A i b' a₁) *
          ((if r' = r₂ then (1 : ℂ) else 0) * A i b' a₂) =
        (if r₁ = r₂ then 1 else 0) * ∑ b' : b, star (A i b' a₁) * A i b' a₂ := by
      intro i
      rw [Finset.sum_eq_single r₁]
      · by_cases hr : r₁ = r₂
        · subst hr; simp
        · simp [hr]
      · intro r' _ hr'; refine Finset.sum_eq_zero fun b' _ => by simp [hr']
      · intro h; exact absurd (Finset.mem_univ r₁) h
    simp_rw [h1, ← Finset.mul_sum]
    have htp := congr_fun (congr_fun hA_tp a₁) a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at htp
    rw [htp]
    by_cases hr : r₁ = r₂ <;> by_cases ha : a₁ = a₂ <;> simp [hr, ha]

private lemma ptraceLeft_purificationProj {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    ptraceLeft (purificationProj ρ) = ρ := by
  have hH := hρ.1.isHermitian
  have hsq : cfc Real.sqrt ρ * (cfc Real.sqrt ρ)ᴴ = ρ := by
    rw [cfc_spectral_sum hH Real.sqrt, Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      (proj_isHermitian _).eq, proj_mul_proj]
    have hinner : ∀ k : a,
        ∑ l : a,
          (Real.sqrt (hH.eigenvalues k) : ℂ) •
            ((Real.sqrt (hH.eigenvalues l) : ℂ) •
              ((star (hH.eigenvectorBasis l).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp) •
                vecMulVec (hH.eigenvectorBasis l).ofLp (star (hH.eigenvectorBasis k).ofLp))) =
        (hH.eigenvalues k : ℂ) • proj (hH.eigenvectorBasis k).ofLp := by
      intro k
      rw [Finset.sum_eq_single k]
      · rw [eigenvector_orthonormal hH k k, if_pos rfl, one_smul, smul_smul]
        congr 1; norm_cast; exact Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg k)
      · intro l _ hlk
        rw [eigenvector_orthonormal hH l k, if_neg hlk, zero_smul, smul_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    exact (spectral_sum hH).symm
  ext i j
  have hij := congr_fun (congr_fun hsq i) j
  simpa [ptraceLeft, purificationProj, purification, vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Pi.star_apply] using hij

private lemma isDensity_purificationProj {a : Type} [Fintype a] [DecidableEq a]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) : IsDensity (purificationProj ρ) := by
  refine ⟨proj_posSemidef _, ?_⟩
  rw [← trace_ptraceLeft, ptraceLeft_purificationProj hρ, hρ.2]

private lemma isChannel_linear {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) :
    (∀ X Y, F (X + Y) = F X + F Y) ∧ (∀ s : Finset a, ∀ f : a → Matrix a a ℂ,
      F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i)) := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  refine ⟨fun X Y => by simp [hA_eq, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib],
    fun s f => ?_⟩
  simp only [hA_eq, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

private lemma ptraceLeft_idTensor {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {F : Op a b} (hF : IsChannel F) (X : Matrix (r × a) (r × a) ℂ) :
    ptraceLeft (idTensor r F X) = F (ptraceLeft X) := by
  obtain ⟨k, A, hA_eq, _⟩ := hF
  ext i j
  simp only [ptraceLeft, idTensor]
  rw [hA_eq (ptraceLeft X)]
  have hL : ∀ r' : r, F (Matrix.of fun k l => X (r', k) (r', l)) i j =
      ∑ m : Fin k, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) := by
    intro r'; rw [hA_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.sum_mul]
  change ∑ r' : r, F (Matrix.of fun k l => X (r', k) (r', l)) i j = _
  simp_rw [hL]
  simp only [ptraceLeft, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  calc ∑ r' : r, ∑ m : Fin k, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l)
      = ∑ m : Fin k, ∑ r' : r, ∑ l : a, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_comm
    _ = ∑ m : Fin k, ∑ l : a, ∑ r' : r, ∑ t : a, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m : Fin k, ∑ l : a, ∑ t : a, ∑ r' : r, A m i t * X (r', t) (r', l) * star (A m j l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm

private lemma idTensor_comp {r a b c : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (D : Op b c) (E : Op a b) (X : Matrix (r × a) (r × a) ℂ) :
    idTensor r (D ∘ E) X = idTensor r D (idTensor r E X) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  rfl


private lemma coherentInfo_data_processing {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {ρ : Matrix a a ℂ} (hρ : IsDensity ρ)
    {E : Op a b} (hE : IsChannel E) {D : Op b c} (hD : IsChannel D) :
    coherentInfo ρ (D ∘ E) ≤ coherentInfo ρ E :=
  QCapNoEncoding.coherentInfo_data_processing ρ hρ E hE D hD

private lemma entFidelity_eq_expect_purification {s : Type} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : IsDensity ρ) {Φ : Op s s} (hΦ : IsChannel Φ) :
    entFidelity ρ Φ = expect (purification ρ) (idTensor s Φ (purificationProj ρ)) := by
  obtain ⟨k, K, hK_eq, hK_tp⟩ := hΦ
  have hH := hρ.1.isHermitian
  have hS_herm : (cfc Real.sqrt ρ).IsHermitian := by
    rw [cfc_spectral_sum hH Real.sqrt]
    change (∑ i : s, (Real.sqrt (hH.eigenvalues i) : ℂ) • proj (hH.eigenvectorBasis i).ofLp)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian _).eq]
  have hSS : cfc Real.sqrt ρ * cfc Real.sqrt ρ = ρ := by
    have h1 := ptraceLeft_purificationProj hρ
    ext i j
    have hij := congr_fun (congr_fun h1 i) j
    simp only [ptraceLeft, purificationProj, purification, vecMulVec_apply, Pi.star_apply,
      Matrix.mul_apply] at hij ⊢
    rw [← hij]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hSr : (cfc Real.sqrt ρ) r j = star ((cfc Real.sqrt ρ) j r) := by
      have := congr_fun (congr_fun hS_herm.eq r) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hSr]
  -- Compute entFidelity via Kraus operators
  have hfid_kraus : entFidelity ρ Φ = ∑ i : Fin k, Complex.normSq (K i * ρ).trace := by
    have htr : (Φ ρ).trace = 1 := by rw [isChannel_trace ⟨k, K, hK_eq, hK_tp⟩, hρ.2]
    have hF_single : ∀ j j' l l' : s,
        Φ (Matrix.single j j' 1) l l' = ∑ i : Fin k, K i l j * star (K i l' j') := by
      intro j j' l l'; rw [hK_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single j]
        · simp
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro v _ hv
        have h0 : ∑ u : s, K i l u * (if j = u ∧ j' = v then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j') h
    unfold entFidelity
    rw [htr, Complex.one_re, div_one]
    have hnum : (∑ j : s, ∑ l : s, ∑ j' : s, ∑ l' : s,
        ρ j l * star (ρ j' l') * Φ (Matrix.single j j' 1) l l') =
        ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
      simp_rw [hF_single, Finset.mul_sum]
      calc ∑ j : s, ∑ l : s, ∑ j' : s, ∑ l' : s, ∑ i : Fin k,
            ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
          = ∑ i : Fin k, ∑ l : s, ∑ j : s, ∑ l' : s, ∑ j' : s,
            (K i l j * ρ j l) * (star (K i l' j') * star (ρ j' l')) := by
              trans ∑ j, ∑ l, ∑ j', ∑ i, ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
              · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                  Finset.sum_congr rfl fun j' _ => Finset.sum_comm
              trans ∑ j, ∑ l, ∑ i, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
              · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
              trans ∑ j, ∑ i, ∑ l, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
              · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j' _ => by ring
        _ = ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) :=
              Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
    rw [hnum, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hfid_kraus]
  unfold expect
  have hexp : star (purification ρ) ⬝ᵥ (idTensor s Φ (purificationProj ρ) *ᵥ purification ρ) =
      ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
    have htr_i : ∀ i : Fin k,
        (K i * ρ).trace = ∑ r : s, ∑ q : s, ∑ q' : s,
          star (purification ρ (r, q)) * K i q q' * purification ρ (r, q') := by
      intro i
      conv_lhs => rw [← hSS]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, purification, Finset.mul_sum]
      calc ∑ q : s, ∑ q' : s, ∑ r : s, K i q q' * (cfc Real.sqrt ρ q' r * cfc Real.sqrt ρ r q)
          = ∑ q : s, ∑ r : s, ∑ q' : s, K i q q' * (cfc Real.sqrt ρ q' r * cfc Real.sqrt ρ r q) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ r : s, ∑ q : s, ∑ q' : s,
            star (cfc Real.sqrt ρ q r) * K i q q' * cfc Real.sqrt ρ q' r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun q' _ => ?_
            have hSr : cfc Real.sqrt ρ r q = star (cfc Real.sqrt ρ q r) := by
              have := congr_fun (congr_fun hS_herm.eq r) q
              simpa [Matrix.conjTranspose_apply] using this.symm
            rw [hSr]; ring
    have hinner : star (purification ρ) ⬝ᵥ (idTensor s Φ (purificationProj ρ) *ᵥ purification ρ) =
        ∑ i : Fin k, (∑ r : s, ∑ q : s, ∑ q' : s,
          star (purification ρ (r, q)) * K i q q' * purification ρ (r, q')) *
          star (∑ r : s, ∑ q : s, ∑ q' : s,
            star (purification ρ (r, q)) * K i q q' * purification ρ (r, q')) := by
      have hid_kraus : idTensor s Φ (purificationProj ρ) =
          ∑ i : Fin k, proj (Matrix.kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K i) *ᵥ purification ρ) := by
        ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
        simp only [idTensor, purificationProj, vecMulVec_apply, Pi.star_apply]
        change Φ (Matrix.of fun k l => purification ρ (r₁, k) * star (purification ρ (r₂, l))) q₁ q₂ = _
        rw [hK_eq]
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          proj, vecMulVec_apply, mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (∑ x : s, ∑ y : s, (if r₁ = x then (1 : ℂ) else 0) * K i q₁ y *
            purification ρ (x, y)) = ∑ y : s, K i q₁ y * purification ρ (r₁, y) := by
          rw [Finset.sum_eq_single r₁]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ r₁) h
        have h2 : (∑ x : s, ∑ y : s, (if r₂ = x then (1 : ℂ) else 0) * K i q₂ y *
            purification ρ (x, y)) = ∑ y : s, K i q₂ y * purification ρ (r₂, y) := by
          rw [Finset.sum_eq_single r₂]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ r₂) h
        rw [h1, h2, star_sum, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul']; ring
      rw [hid_kraus, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
      have hv : star (purification ρ) ⬝ᵥ
          (Matrix.kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K i) *ᵥ purification ρ) =
          ∑ r : s, ∑ q : s, ∑ q' : s,
            star (purification ρ (r, q)) * K i q q' * purification ρ (r, q') := by
        simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, Pi.star_apply]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single r]
        · simp [Finset.mul_sum, mul_assoc]
        · intro r' _ hr'; refine Finset.sum_eq_zero fun q' _ => by simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ r) h
      have hconj : star (Matrix.kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K i) *ᵥ purification ρ) ⬝ᵥ
          purification ρ = star (star (purification ρ) ⬝ᵥ
          (Matrix.kroneckerMap (· * ·) (1 : Matrix s s ℂ) (K i) *ᵥ purification ρ)) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj, hv, mul_comm]
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← htr_i i, Complex.star_def, Complex.mul_conj]
  rw [hexp, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma conjTranspose_mul_mul_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix α α ℂ} (hM : M.PosSemidef) (A : Matrix α β ℂ) :
    (Aᴴ * M * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · change (Aᴴ * M * A)ᴴ = Aᴴ * M * A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hM.1.eq, Matrix.mul_assoc]
  · have hdot : star x ⬝ᵥ ((Aᴴ * M * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (M *ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ i, ∑ j, ∑ p, ∑ q, star (x i) * (star (A q i) * M q p * A p j * x j)
          = ∑ i, ∑ q, ∑ j, ∑ p, star (x i) * (star (A q i) * M q p * A p j * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            trans ∑ j, ∑ q, ∑ p, star (x i) * (star (A q i) * M q p * A p j * x j)
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q, ∑ p, ∑ j, ∑ i, star (A q i) * star (x i) * (M q p * (A p j * x j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            trans ∑ i, ∑ p, ∑ j, star (x i) * (star (A q i) * M q p * A p j * x j)
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]; exact hM.2 _

private lemma entropy_le_pinching {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensity σ) {ψ : ι → ℂ} (hψ : IsUnitVec ψ) :
    entropy σ ≤ entropy (proj ψ * σ * proj ψ + (1 - proj ψ) * σ * (1 - proj ψ)) := by
  let P : Matrix ι ι ℂ := proj ψ
  let U : Matrix ι ι ℂ := (2 : ℂ) • P - 1
  have hPP : P * P = P := by rw [proj_mul_proj, hψ]; simp [P, proj]
  have hPH : Pᴴ = P := (proj_isHermitian ψ).eq
  have hUH : Uᴴ = U := by simp [U, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPH]
  have hUU : U * Uᴴ = 1 := by
    rw [hUH]
    calc ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1)
        = (4 : ℂ) • (P * P) - (2 : ℂ) • P - (2 : ℂ) • P + 1 := by
          ext i j
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
      _ = 1 := by rw [hPP]; ext i j; simp; ring
  have hUhU : Uᴴ * U = 1 := by rw [hUH] at hUU ⊢; exact hUU
  have hpinch_eq : proj ψ * σ * proj ψ + (1 - proj ψ) * σ * (1 - proj ψ) =
      (((1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • (U * σ * Uᴴ)) := by
    rw [hUH]
    have hUσU : U * σ * U = (4 : ℂ) • (P * σ * P) - (2 : ℂ) • (P * σ) - (2 : ℂ) • (σ * P) + σ := by
      ext i j
      simp only [U, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have hL : P * σ * P + (1 - P) * σ * (1 - P) = (2 : ℂ) • (P * σ * P) - P * σ - σ * P + σ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      ext i j; simp; ring
    rw [hL, hUσU]
    ext i j; simp; ring
  rw [hpinch_eq]
  let σ' := ((1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • (U * σ * Uᴴ)
  have hσ'_psd : σ'.PosSemidef := by
    have hUσ_psd : (U * σ * Uᴴ).PosSemidef := by
      have := conjTranspose_mul_mul_posSemidef hσ.1 Uᴴ
      rwa [Matrix.conjTranspose_conjTranspose] at this
    exact (real_smul_posSemidef hσ.1 (by norm_num)).add (real_smul_posSemidef hUσ_psd (by norm_num))
  have hσH := hσ.1.isHermitian
  have hσ'H := hσ'_psd.isHermitian
  let v : ι → ι → ℂ := fun j => (hσH.eigenvectorBasis j).ofLp
  let e : ι → ι → ℂ := fun k => (hσ'H.eigenvectorBasis k).ofLp
  have hparseval : ∀ {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ),
      ∑ k : ι, Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ x) = (star x ⬝ᵥ x).re := by
    intro M hM x
    have h1 : (1 : Matrix ι ι ℂ) = ∑ k : ι, proj (hM.eigenvectorBasis k).ofLp := by
      have hu : (1 : Matrix ι ι ℂ) = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun _ : ι => (1 : ℂ)) * (star hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
        rw [diagonal_one, Matrix.mul_one, hM.eigenvectorUnitary.prop.2]
      ext i j
      have hij := congr_fun (congr_fun hu i) j
      rw [hij]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, proj, vecMulVec_apply,
        Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hdot : star x ⬝ᵥ x =
        ∑ k : ι, ((Complex.normSq (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ x) : ℝ) : ℂ) := by
      have hx : star x ⬝ᵥ x = star x ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ x) := by rw [Matrix.one_mulVec]
      rw [hx, h1, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [proj_mulVec, dotProduct_smul, smul_eq_mul]
      have hconj : star x ⬝ᵥ (hM.eigenvectorBasis k).ofLp =
          star (star (hM.eigenvectorBasis k).ofLp ⬝ᵥ x) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj, Complex.star_def, Complex.mul_conj]
    have hre := congr_arg Complex.re hdot
    simpa [Complex.re_sum] using hre.symm
  have hquad_spec : ∀ {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x : ι → ℂ),
      (star x ⬝ᵥ (M *ᵥ x)).re =
        ∑ j : ι, Complex.normSq (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x) * hM.eigenvalues j := by
    intro M hM x
    have hdot : star x ⬝ᵥ (M *ᵥ x) =
        ∑ j : ι, ((Complex.normSq (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x) * hM.eigenvalues j : ℝ) : ℂ) := by
      conv_lhs => rw [spectral_sum hM, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, proj_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hconj : star x ⬝ᵥ (hM.eigenvectorBasis j).ofLp =
          star (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj, Complex.star_def, Complex.ofReal_mul]
      calc (hM.eigenvalues j : ℂ) * (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x *
              starRingEnd ℂ (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x))
          = (hM.eigenvalues j : ℂ) * (Complex.normSq (star (hM.eigenvectorBasis j).ofLp ⬝ᵥ x) : ℂ) := by
            rw [Complex.mul_conj]
        _ = _ := mul_comm _ _
    have hre := congr_arg Complex.re hdot
    simpa [Complex.re_sum] using hre
  have hU_adj : ∀ x y : ι → ℂ, star x ⬝ᵥ (U *ᵥ y) = star (Uᴴ *ᵥ x) ⬝ᵥ y := by
    intro x y
    simp only [dotProduct, mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hU_norm : ∀ x : ι → ℂ, star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    intro x
    rw [hU_adj, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
  have hUh_norm : ∀ x : ι → ℂ, star (Uᴴ *ᵥ x) ⬝ᵥ (Uᴴ *ᵥ x) = star x ⬝ᵥ x := by
    intro x; rw [hUH]; exact hU_norm x
  have hnormSq_symm : ∀ x y : ι → ℂ, Complex.normSq (star x ⬝ᵥ y) = Complex.normSq (star y ⬝ᵥ x) := by
    intro x y
    have hconj : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [hconj, Complex.star_def, Complex.normSq_conj]
  -- Express each eigenvalue `hσ'H.eigenvalues k` as a convex combination of `hσH.eigenvalues j`
  let W : ι → Bool × ι → ℝ := fun k p =>
    (1 / 2 : ℝ) * if p.1 then Complex.normSq (star (v p.2) ⬝ᵥ e k)
      else Complex.normSq (star (v p.2) ⬝ᵥ (Uᴴ *ᵥ e k))
  have hW_nn : ∀ k p, 0 ≤ W k p := fun k ⟨b, j⟩ => by
    cases b <;> exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  have hW_row : ∀ k : ι, ∑ p : Bool × ι, W k p = 1 := by
    intro k
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [W, ↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
    have h1 := hparseval hσH (e k)
    have h2 := hparseval hσH (Uᴴ *ᵥ e k)
    have hek : star (e k) ⬝ᵥ e k = 1 := by simpa [e] using eigenvector_orthonormal hσ'H k k
    rw [hUh_norm, hek, Complex.one_re] at h2
    rw [hek, Complex.one_re] at h1
    change (1 / 2 : ℝ) * (∑ j : ι, Complex.normSq (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ e k)) +
      (1 / 2 : ℝ) * (∑ j : ι, Complex.normSq (star (hσH.eigenvectorBasis j).ofLp ⬝ᵥ (Uᴴ *ᵥ e k))) = 1
    rw [h1, h2]; ring
  have hW_col : ∀ j : ι, ∑ k : ι, (W k (true, j) + W k (false, j)) = 1 := by
    intro j
    simp only [W, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ k : ι, Complex.normSq (star (v j) ⬝ᵥ e k) = 1 := by
      have hsym : ∀ k, Complex.normSq (star (v j) ⬝ᵥ e k) = Complex.normSq (star (e k) ⬝ᵥ v j) :=
        fun k => hnormSq_symm (v j) (e k)
      simp_rw [hsym]
      have hp := hparseval hσ'H (v j)
      have hvj : star (v j) ⬝ᵥ v j = 1 := by simpa [v] using eigenvector_orthonormal hσH j j
      rw [hvj, Complex.one_re] at hp; exact hp
    have h2 : ∑ k : ι, Complex.normSq (star (v j) ⬝ᵥ (Uᴴ *ᵥ e k)) = 1 := by
      have hsym : ∀ k, Complex.normSq (star (v j) ⬝ᵥ (Uᴴ *ᵥ e k)) =
          Complex.normSq (star (e k) ⬝ᵥ (U *ᵥ v j)) := fun k => by
        rw [hnormSq_symm, ← hU_adj, hnormSq_symm]
      simp_rw [hsym]
      have hp := hparseval hσ'H (U *ᵥ v j)
      have hvj : star (v j) ⬝ᵥ v j = 1 := by simpa [v] using eigenvector_orthonormal hσH j j
      rw [hU_norm, hvj, Complex.one_re] at hp; exact hp
    rw [h1, h2]; ring
  have hlam'_eq : ∀ k : ι, hσ'H.eigenvalues k = ∑ p : Bool × ι, W k p * hσH.eigenvalues p.2 := by
    intro k
    have hev : (star (e k) ⬝ᵥ (σ' *ᵥ e k)).re = hσ'H.eigenvalues k := by
      rw [hquad_spec hσ'H (e k), Finset.sum_eq_single k]
      · have hkk : star (e k) ⬝ᵥ e k = 1 := by simpa [e] using eigenvector_orthonormal hσ'H k k
        change Complex.normSq (star (e k) ⬝ᵥ e k) * hσ'H.eigenvalues k = _
        rw [hkk, Complex.normSq_one, one_mul]
      · intro j _ hjk
        have hjk' : star (e j) ⬝ᵥ e k = 0 := by
          simpa [e, if_neg hjk] using eigenvector_orthonormal hσ'H j k
        change Complex.normSq (star (e j) ⬝ᵥ e k) * hσ'H.eigenvalues j = 0
        rw [hjk', map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [← hev]
    have hUσ_quad : star (e k) ⬝ᵥ ((U * σ * Uᴴ) *ᵥ e k) =
        star (Uᴴ *ᵥ e k) ⬝ᵥ (σ *ᵥ (Uᴴ *ᵥ e k)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_adj]
    have hsplit : (star (e k) ⬝ᵥ (σ' *ᵥ e k)).re =
        (1 / 2 : ℝ) * (star (e k) ⬝ᵥ (σ *ᵥ e k)).re +
        (1 / 2 : ℝ) * (star (Uᴴ *ᵥ e k) ⬝ᵥ (σ *ᵥ (Uᴴ *ᵥ e k))).re := by
      simp only [σ', Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hUσ_quad, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsplit, hquad_spec hσH (e k), hquad_spec hσH (Uᴴ *ᵥ e k),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [W, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum, mul_assoc]
    rfl
  -- Apply Jensen's inequality for concave `Real.negMulLog` and sum over `k`
  have hjensen : ∀ k : ι,
      ∑ p : Bool × ι, W k p * Real.negMulLog (hσH.eigenvalues p.2) ≤
      Real.negMulLog (hσ'H.eigenvalues k) := by
    intro k
    rw [hlam'_eq k]
    have h := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset (Bool × ι)))
      (w := W k) (p := fun q : Bool × ι => hσH.eigenvalues q.2)
      (fun p _ => hW_nn k p) (hW_row k) (fun p _ => hσ.1.eigenvalues_nonneg p.2)
    simpa only [smul_eq_mul] using h
  rw [entropy_eq_sum_eigenvalues hσH, entropy_eq_sum_eigenvalues hσ'H]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.log_pos one_lt_two))
  calc ∑ j : ι, Real.negMulLog (hσH.eigenvalues j)
      = ∑ j : ι, (∑ k : ι, (W k (true, j) + W k (false, j))) * Real.negMulLog (hσH.eigenvalues j) :=
        Finset.sum_congr rfl fun j _ => by rw [hW_col j, one_mul]
    _ = ∑ k : ι, ∑ p : Bool × ι, W k p * Real.negMulLog (hσH.eigenvalues p.2) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ k : ι, Real.negMulLog (hσ'H.eigenvalues k) := Finset.sum_le_sum fun k _ => hjensen k

private lemma quantum_fano_weak {s : Type} [Fintype s] [DecidableEq s] [Nonempty s]
    {ρ : Matrix s s ℂ} (hρ : IsDensity ρ) {Φ : Op s s} (hΦ : IsChannel Φ) :
    entropyExchange ρ Φ ≤ 1 + 2 * (1 - entFidelity ρ Φ) * Real.logb 2 (Fintype.card s) := by
  let ψ : s × s → ℂ := purification ρ
  let σ : Matrix (s × s) (s × s) ℂ := idTensor s Φ (purificationProj ρ)
  have hσ_dens : IsDensity σ :=
    ⟨isChannel_posSemidef (isChannel_idTensor hΦ) (isDensity_purificationProj hρ).1,
     by rw [isChannel_trace (isChannel_idTensor hΦ), (isDensity_purificationProj hρ).2]⟩
  have hψ_unit : IsUnitVec ψ := by
    unfold IsUnitVec
    rw [← trace_proj ψ]
    exact (isDensity_purificationProj hρ).2
  have hSe : entropyExchange ρ Φ = entropy σ := by
    unfold entropyExchange BNSNoisyChannel.normalize
    rw [hσ_dens.2, inv_one, one_smul]
  have hFe : entFidelity ρ Φ = expect ψ σ := entFidelity_eq_expect_purification hρ hΦ
  rw [hSe, hFe]
  have hpinch := entropy_le_pinching hσ_dens hψ_unit
  set F : ℝ := expect ψ σ
  set Q : Matrix (s × s) (s × s) ℂ := (1 - proj ψ) * σ * (1 - proj ψ)
  have hPσP : proj ψ * σ * proj ψ = (F : ℂ) • proj ψ := by
    have hreal : star ψ ⬝ᵥ (σ *ᵥ ψ) = (F : ℂ) := by
      have him : (star ψ ⬝ᵥ (σ *ᵥ ψ)).im = 0 := by
        have hconj : star (star ψ ⬝ᵥ (σ *ᵥ ψ)) = star ψ ⬝ᵥ (σ *ᵥ ψ) := by
          simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Pi.star_apply,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hH := congr_fun (congr_fun hσ_dens.1.isHermitian.eq i) j
          simp only [Matrix.conjTranspose_apply] at hH
          rw [hH]; ring
        have := congr_arg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simp [him])
    ext i j
    simp only [Matrix.mul_apply, proj, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply]
    have hfactor : ∑ k, (∑ l, ψ i * star (ψ l) * σ l k) * (ψ k * star (ψ j)) =
        (star ψ ⬝ᵥ (σ *ᵥ ψ)) * (ψ i * star (ψ j)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, hreal]
  have hQ_psd : Q.PosSemidef := by
    have h1P : (1 - proj ψ)ᴴ = 1 - proj ψ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (proj_isHermitian ψ).eq]
    have := conjTranspose_mul_mul_posSemidef hσ_dens.1 (1 - proj ψ)
    rwa [h1P] at this
  have hQ_H := hQ_psd.isHermitian
  have hQψ : Q *ᵥ ψ = 0 := by
    have h1 : (1 - proj ψ) *ᵥ ψ = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, proj_mulVec, hψ_unit, one_smul, sub_self]
    rw [show Q *ᵥ ψ = (1 - proj ψ) *ᵥ (σ *ᵥ ((1 - proj ψ) *ᵥ ψ)) by
        simp only [Q, ← Matrix.mulVec_mulVec, Matrix.mul_assoc],
      h1, Matrix.mulVec_zero, Matrix.mulVec_zero]
  let posIdx : Finset (s × s) := Finset.univ.filter (fun k => 0 < hQ_H.eigenvalues k)
  have hortho_ψ : ∀ k ∈ posIdx, star ψ ⬝ᵥ (hQ_H.eigenvectorBasis k).ofLp = 0 := by
    intro k hk
    have hkpos : 0 < hQ_H.eigenvalues k := (Finset.mem_filter.mp hk).2
    have h1 : (hQ_H.eigenvalues k : ℂ) * (star ψ ⬝ᵥ (hQ_H.eigenvectorBasis k).ofLp) = 0 := by
      have heig : Q *ᵥ (hQ_H.eigenvectorBasis k).ofLp =
          (hQ_H.eigenvalues k : ℂ) • (hQ_H.eigenvectorBasis k).ofLp := by
        simpa [Complex.real_smul] using hQ_H.mulVec_eigenvectorBasis k
      calc (hQ_H.eigenvalues k : ℂ) * (star ψ ⬝ᵥ (hQ_H.eigenvectorBasis k).ofLp)
          = star ψ ⬝ᵥ ((hQ_H.eigenvalues k : ℂ) • (hQ_H.eigenvectorBasis k).ofLp) := by
            rw [dotProduct_smul, smul_eq_mul]
        _ = star ψ ⬝ᵥ (Q *ᵥ (hQ_H.eigenvectorBasis k).ofLp) := by rw [heig]
        _ = star (Q *ᵥ ψ) ⬝ᵥ (hQ_H.eigenvectorBasis k).ofLp := by
            simp only [dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have := congr_fun (congr_fun hQ_H.eq i) j
            simp only [Matrix.conjTranspose_apply] at this
            rw [← this, star_star]; ring
        _ = 0 := by rw [hQψ]; simp
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hkpos))
  -- Write `proj ψ * σ * proj ψ + Q` as an orthonormal expansion over `Option (s × s)`
  let idxSet : Finset (Option (s × s)) := insert none (posIdx.image some)
  let c : Option (s × s) → ℝ := fun o =>
    match o with
    | none => F
    | some k => hQ_H.eigenvalues k
  let u : Option (s × s) → (s × s → ℂ) := fun o =>
    match o with
    | none => ψ
    | some k => (hQ_H.eigenvectorBasis k).ofLp
  have hu : ∀ a ∈ idxSet, ∀ b ∈ idxSet, star (u a) ⬝ᵥ u b = if a = b then 1 else 0 := by
    intro a ha b hb
    rcases a with _ | k <;> rcases b with _ | l
    · simpa [u, IsUnitVec] using hψ_unit
    · have hl : l ∈ posIdx := by
        have := Finset.mem_insert.mp hb
        rcases this with h | h
        · exact absurd h (by simp)
        · rcases Finset.mem_image.mp h with ⟨l', hl', heq⟩
          exact (Option.some.inj heq) ▸ hl'
      simpa [u] using hortho_ψ l hl
    · have hk : k ∈ posIdx := by
        have := Finset.mem_insert.mp ha
        rcases this with h | h
        · exact absurd h (by simp)
        · rcases Finset.mem_image.mp h with ⟨k', hk', heq⟩
          exact (Option.some.inj heq) ▸ hk'
      have hconj : star (hQ_H.eigenvectorBasis k).ofLp ⬝ᵥ ψ =
          star (star ψ ⬝ᵥ (hQ_H.eigenvectorBasis k).ofLp) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      simp [u, hconj, hortho_ψ k hk]
    · simp only [u, eigenvector_orthonormal hQ_H k l, Option.some.injEq]
  have hQ_pos_sum : Q = ∑ k ∈ posIdx, (hQ_H.eigenvalues k : ℂ) • proj (hQ_H.eigenvectorBasis k).ofLp := by
    conv_lhs => rw [spectral_sum hQ_H]
    rw [← Finset.sum_subset (Finset.subset_univ posIdx)]
    intro k _ hk
    have hk0 : hQ_H.eigenvalues k = 0 :=
      le_antisymm (by simpa [posIdx] using hk) (hQ_psd.eigenvalues_nonneg k)
    simp [hk0]
  have hpinch_decomp : proj ψ * σ * proj ψ + Q = ∑ o ∈ idxSet, (c o : ℂ) • proj (u o) := by
    rw [hPσP, hQ_pos_sum]
    have hnone : none ∉ posIdx.image some := by simp
    rw [Finset.sum_insert hnone, Finset.sum_image (fun x _ y _ h => Option.some.inj h)]
  have hent_pinch : entropy (proj ψ * σ * proj ψ + Q) =
      (Real.negMulLog F + ∑ k : s × s, Real.negMulLog (hQ_H.eigenvalues k)) / Real.log 2 := by
    rw [hpinch_decomp, entropy_of_orthonormal_expansion idxSet c u hu]
    have hnone : none ∉ posIdx.image some := by simp
    rw [Finset.sum_insert hnone, Finset.sum_image (fun x _ y _ h => Option.some.inj h)]
    congr 1; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ posIdx)]
    intro k _ hk
    have hk0 : hQ_H.eigenvalues k = 0 :=
      le_antisymm (by simpa [posIdx] using hk) (hQ_psd.eigenvalues_nonneg k)
    simp [hk0]
  -- Trace of Q equals 1 - F
  have hQ_tr : ∑ k : s × s, hQ_H.eigenvalues k = 1 - F := by
    rw [sum_eigenvalues_eq_trace_re hQ_H]
    have htr_sum : (proj ψ * σ * proj ψ + Q).trace = σ.trace := by
      have h1 : (proj ψ * σ * proj ψ).trace = (proj ψ * σ).trace := by
        calc (proj ψ * σ * proj ψ).trace = (proj ψ * (proj ψ * σ)).trace := Matrix.trace_mul_comm _ _
          _ = ((proj ψ * proj ψ) * σ).trace := by rw [Matrix.mul_assoc]
          _ = (proj ψ * σ).trace := by rw [proj_mul_proj, hψ_unit]; simp [proj]
      have h2 : Q.trace = ((1 - proj ψ) * σ).trace := by
        have h1P_sq : (1 - proj ψ) * (1 - proj ψ) = 1 - proj ψ := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            proj_mul_proj, hψ_unit]
          simp [proj]
        calc Q.trace = ((1 - proj ψ) * ((1 - proj ψ) * σ)).trace := Matrix.trace_mul_comm _ _
          _ = (((1 - proj ψ) * (1 - proj ψ)) * σ).trace := by rw [Matrix.mul_assoc]
          _ = ((1 - proj ψ) * σ).trace := by rw [h1P_sq]
      rw [Matrix.trace_add, h1, h2, ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel,
        Matrix.one_mul]
    rw [Matrix.trace_add, hPσP, Matrix.trace_smul, trace_proj, hψ_unit, hσ_dens.2] at htr_sum
    have hre := congr_arg Complex.re htr_sum
    simp only [Complex.add_re, smul_eq_mul, mul_one, Complex.ofReal_re, Complex.one_re] at hre
    linarith
  -- Apply Jensen to `∑ k : s × s, Real.negMulLog (hQ_H.eigenvalues k)`
  have hd_pos : (0 : ℝ) < Fintype.card (s × s) := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : s × s => (Fintype.card (s × s) : ℝ)⁻¹)
    (p := fun k : s × s => hQ_H.eigenvalues k)
    (fun _ _ => inv_nonneg.mpr (le_of_lt hd_pos))
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hd_pos)])
    (fun k _ => hQ_psd.eigenvalues_nonneg k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hQ_tr] at hjensen
  have hQ_ent_le : ∑ k : s × s, Real.negMulLog (hQ_H.eigenvalues k) ≤
      Real.negMulLog (1 - F) + (1 - F) * Real.log (Fintype.card (s × s)) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen (le_of_lt hd_pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul] at h1
    have hrhs : (Fintype.card (s × s) : ℝ) * Real.negMulLog ((Fintype.card (s × s) : ℝ)⁻¹ * (1 - F)) =
        Real.negMulLog (1 - F) + (1 - F) * Real.log (Fintype.card (s × s)) := by
      simp only [Real.negMulLog]
      by_cases h1F : 1 - F = 0
      · simp [h1F]
      · rw [Real.log_mul (inv_ne_zero (ne_of_gt hd_pos)) h1F, Real.log_inv]
        field_simp [ne_of_gt hd_pos]; ring
    rwa [hrhs] at h1
  -- Bound `Real.negMulLog F + Real.negMulLog (1 - F) ≤ Real.log 2`
  have hF_nn : 0 ≤ F := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ_dens.1).2 ψ
    have : (0 : ℂ) ≤ star ψ ⬝ᵥ (σ *ᵥ ψ) := h
    exact (Complex.nonneg_iff.mp this).1
  have h1F_nn : 0 ≤ 1 - F := by
    rw [← hQ_tr]; exact Finset.sum_nonneg fun k _ => hQ_psd.eigenvalues_nonneg k
  have hbin_le : Real.negMulLog F + Real.negMulLog (1 - F) ≤ Real.log 2 := by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := (Finset.univ : Finset (Fin 2)))
      (w := fun _ : Fin 2 => (1 / 2 : ℝ))
      (p := fun i : Fin 2 => if i = 0 then F else 1 - F)
      (fun _ _ => by norm_num)
      (by simp [Fin.sum_univ_two])
      (fun i _ => by fin_cases i <;> simp [hF_nn, h1F_nn])
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, smul_eq_mul] at hj
    have hsum1 : 1 / 2 * F + 1 / 2 * (1 - F) = 1 / 2 := by ring
    rw [hsum1] at hj
    simp only [Real.negMulLog, one_div, Real.log_inv] at hj ⊢
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard_ss : Real.log (Fintype.card (s × s)) / Real.log 2 = 2 * Real.logb 2 (Fintype.card s) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.logb]
    ring
  calc entropy σ
      ≤ entropy (proj ψ * σ * proj ψ + Q) := hpinch
    _ = (Real.negMulLog F + ∑ k : s × s, Real.negMulLog (hQ_H.eigenvalues k)) / Real.log 2 := hent_pinch
    _ ≤ (Real.negMulLog F + (Real.negMulLog (1 - F) + (1 - F) * Real.log (Fintype.card (s × s)))) /
          Real.log 2 := div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2)
    _ = (Real.negMulLog F + Real.negMulLog (1 - F)) / Real.log 2 +
          (1 - F) * (Real.log (Fintype.card (s × s)) / Real.log 2) := by ring
    _ ≤ Real.log 2 / Real.log 2 + (1 - F) * (2 * Real.logb 2 (Fintype.card s)) := by
          rw [hcard_ss]
          linarith [div_le_div_of_nonneg_right hbin_le (le_of_lt hlog2)]
    _ = 1 + 2 * (1 - F) * Real.logb 2 (Fintype.card s) := by
          rw [div_self (ne_of_gt hlog2)]; ring

/-! ## Section 4: Superadditivity of `capUnitaryN`, Fekete's lemma, and tensor amplification -/

private lemma tensorPow_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (N : Op a b) (X : Matrix (Fin n → a) (Fin n → a) ℂ)
    (u v : Fin n → b) :
    tensorPow n N X u v =
      ∑ x : Fin n → a, ∑ y : Fin n → a,
        X x y * ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u i) (v i) := by
  let M : (Fin n → a) → (Fin n → a) → Matrix (Fin n → b) (Fin n → b) ℂ :=
    fun x y u' v' => ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u' i) (v' i)
  have h : tensorPow n N X = ∑ x : Fin n → a, ∑ y : Fin n → a, X x y • M x y := rfl
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private lemma isChannel_tensorPow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) {χ : Op a b} (hχ : IsChannel χ) :
    IsChannel (tensorPow n χ) := by
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eF := (Fintype.equivFin (Fin n → Fin mχ)).symm
  let A : (Fin n → Fin mχ) → Matrix (Fin n → b) (Fin n → a) ℂ :=
    fun f u v => ∏ t : Fin n, Kχ (f t) (u t) (v t)
  refine ⟨_, fun idx => A (eF idx), ?_, ?_⟩
  · intro X; dsimp only
    rw [Equiv.sum_comp eF (fun f => A f * X * (A f)ᴴ)]
    ext u v; rw [tensorPow_apply]
    have hKs : ∀ (x y : Fin n → a) (t : Fin n),
        χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) := by
      intro x y t; rw [hKχ_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (y t)]
      · rw [Finset.sum_eq_single (x t)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have h0 : ∑ r : a, Kχ j (u t) r * (if x t = r ∧ y t = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod : ∀ x y : Fin n → a,
        ∏ t : Fin n, χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ f : Fin n → Fin mχ, A f u x * star (A f v y) := by
      intro x y
      simp_rw [hKs]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => by
        simp only [A, Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc ∑ x, ∑ y, ∑ f, X x y * (A f u x * star (A f v y))
        = ∑ x, ∑ f, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f, ∑ x, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_comm
      _ = ∑ f, ∑ y, (∑ x, A f u x * X x y) * star (A f v y) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  · dsimp only
    rw [Equiv.sum_comp eF (fun f => (A f)ᴴ * A f)]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have h1 : ∀ f : Fin n → Fin mχ, ∑ u : Fin n → b,
        star (∏ t, Kχ (f t) (u t) (x t)) * (∏ t, Kχ (f t) (u t) (y t)) =
        ∏ t, ∑ u_t : b, star (Kχ (f t) u_t (x t)) * Kχ (f t) u_t (y t) := by
      intro f; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun t j => ∑ u_t : b, star (Kχ j u_t (x t)) * Kχ j u_t (y t))]
    have htp_e : ∀ t : Fin n, ∑ j : Fin mχ, ∑ u_t : b,
        star (Kχ j u_t (x t)) * Kχ j u_t (y t) = if x t = y t then 1 else 0 := by
      intro t
      have := congr_fun (congr_fun hKχ_tp (x t)) (y t)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ t : Fin n, x t ≠ y t := by by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

private lemma coherentInfo_pure_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ψ : a → ℂ} (hψ : IsUnitVec ψ)
    {E : Op a b} (hE : IsChannel E) :
    coherentInfo (proj ψ) E = 0 := by
  have hρ : IsDensity (proj ψ) := ⟨proj_posSemidef ψ, by rw [trace_proj, hψ]⟩
  have hsqrt : cfc Real.sqrt (proj ψ) = proj ψ := by
    have h1 : proj ψ = ∑ k ∈ (Finset.univ : Finset (Fin 1)), ((1 : ℝ) : ℂ) • proj ((fun _ : Fin 1 => ψ) k) := by
      simp
    rw [h1, cfc_of_orthonormal_expansion Finset.univ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ψ)
      (fun i _ j _ => by rw [Subsingleton.elim i j, if_pos rfl]; exact hψ) Real.sqrt Real.sqrt_zero]
    simp
  have hpur : purificationProj (proj ψ) = tensorState (proj (star ψ)) (proj ψ) := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    unfold purificationProj purification
    rw [hsqrt]
    simp only [vecMulVec_apply, tensorState, kroneckerMap_apply, proj, Pi.star_apply,
      star_mul', star_star]
    ring
  have hid : idTensor a E (purificationProj (proj ψ)) = tensorState (proj (star ψ)) (E (proj ψ)) := by
    rw [hpur]
    obtain ⟨k, A, hA_eq, _⟩ := hE
    ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
    simp only [idTensor, tensorState, kroneckerMap_apply]
    change E (Matrix.of fun k l => proj (star ψ) r₁ r₂ * proj ψ k l) b₁ b₂ = _
    rw [hA_eq, hA_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  have hstar_unit : IsUnitVec (star ψ) := by
    unfold IsUnitVec at hψ ⊢
    simp only [dotProduct, star_star, Pi.star_apply] at hψ ⊢
    convert hψ using 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hstar_dens : IsDensity (proj (star ψ)) := ⟨proj_posSemidef _, by rw [trace_proj, hstar_unit]⟩
  have hEρ_dens : IsDensity (E (proj ψ)) :=
    ⟨isChannel_posSemidef hE hρ.1, by rw [isChannel_trace hE, hρ.2]⟩
  have htr_id : (idTensor a E (purificationProj (proj ψ))).trace = 1 := by
    rw [isChannel_trace (isChannel_idTensor hE), (isDensity_purificationProj hρ).2]
  have hent_star : entropy (proj (star ψ)) = 0 := by
    have h1 : proj (star ψ) = ∑ k ∈ (Finset.univ : Finset (Fin 1)),
        ((1 : ℝ) : ℂ) • proj ((fun _ : Fin 1 => star ψ) k) := by simp
    rw [h1, entropy_of_orthonormal_expansion Finset.univ (fun _ : Fin 1 => (1 : ℝ)) (fun _ => star ψ)
      (fun i _ j _ => by rw [Subsingleton.elim i j, if_pos rfl]; exact hstar_unit)]
    simp
  unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
  rw [hEρ_dens.2, htr_id, inv_one, one_smul, one_smul, hid,
    entropy_tensorState hstar_dens hEρ_dens, hent_star, zero_add, sub_self]

private lemma cfc_sqrt_tensorState {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    cfc Real.sqrt (tensorState A B) = tensorState (cfc Real.sqrt A) (cfc Real.sqrt B) := by
  have hAH := hA.isHermitian
  have hBH := hB.isHermitian
  let u : α × β → α × β → ℂ := fun p q =>
    (hAH.eigenvectorBasis p.1).ofLp q.1 * (hBH.eigenvectorBasis p.2).ofLp q.2
  have hu : ∀ p ∈ (Finset.univ : Finset (α × β)), ∀ q ∈ (Finset.univ : Finset (α × β)),
      star (u p) ⬝ᵥ u q = if p = q then 1 else 0 := by
    intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _
    have hdot : star (u (i₁, j₁)) ⬝ᵥ u (i₂, j₂) =
        (star (hAH.eigenvectorBasis i₁).ofLp ⬝ᵥ (hAH.eigenvectorBasis i₂).ofLp) *
        (star (hBH.eigenvectorBasis j₁).ofLp ⬝ᵥ (hBH.eigenvectorBasis j₂).ofLp) := by
      simp only [u, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hdot, eigenvector_orthonormal hAH i₁ i₂, eigenvector_orthonormal hBH j₁ j₂]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  have hAB : tensorState A B =
      ∑ p : α × β, ((hAH.eigenvalues p.1 * hBH.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hA1 := congr_fun (congr_fun (spectral_sum hAH) a₁) a₂
    have hB1 := congr_fun (congr_fun (spectral_sum hBH) b₁) b₂
    simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
      proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Complex.ofReal_mul, smul_eq_mul, u, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hAB, cfc_of_orthonormal_expansion Finset.univ _ u hu Real.sqrt Real.sqrt_zero]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hA1 := congr_fun (congr_fun (cfc_spectral_sum hAH Real.sqrt) a₁) a₂
  have hB1 := congr_fun (congr_fun (cfc_spectral_sum hBH Real.sqrt) b₁) b₂
  simp only [tensorState, kroneckerMap_apply, hA1, hB1, Matrix.sum_apply, Matrix.smul_apply,
    proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    smul_eq_mul, u, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.sqrt_mul (hA.eigenvalues_nonneg j), Complex.ofReal_mul]
  ring

private lemma capUnitaryN_superadditive {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] {χ : Op a b} (hχ : IsChannel χ) (M N : ℕ) :
    capUnitaryN χ M + capUnitaryN χ N ≤ capUnitaryN χ (M + N) := by
  haveI : Nonempty b := by
    by_contra hb; rw [not_nonempty_iff] at hb
    obtain ⟨a₀⟩ := ‹Nonempty a›
    have hρ : IsDensity (proj (fun x : a => if x = a₀ then (1 : ℂ) else 0)) := by
      refine ⟨proj_posSemidef _, ?_⟩
      simp [trace_proj, dotProduct]
    have htr : (χ (proj (fun x : a => if x = a₀ then (1 : ℂ) else 0))).trace = 0 := by
      simp [Matrix.trace]
    rw [isChannel_trace hχ, hρ.2] at htr; exact one_ne_zero htr
  have hbdd : ∀ K : ℕ, BddAbove {x | ∃ ρ : Matrix (Fin K → a) (Fin K → a) ℂ,
      IsDensity ρ ∧ x = coherentInfo ρ (tensorPow K χ)} := by
    intro K
    refine ⟨(K : ℝ) * Real.logb 2 (Fintype.card b), ?_⟩
    rintro x ⟨ρ, hρ, rfl⟩
    have hK := isChannel_tensorPow K hχ
    have hEρ : IsDensity (tensorPow K χ ρ) :=
      ⟨isChannel_posSemidef hK hρ.1, by rw [isChannel_trace hK, hρ.2]⟩
    have hSe_dens : IsDensity (idTensor (Fin K → a) (tensorPow K χ) (purificationProj ρ)) :=
      ⟨isChannel_posSemidef (isChannel_idTensor hK) (isDensity_purificationProj hρ).1,
       by rw [isChannel_trace (isChannel_idTensor hK), (isDensity_purificationProj hρ).2]⟩
    unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
    rw [hEρ.2, hSe_dens.2, inv_one, one_smul, one_smul]
    have hle := entropy_le_logb_card hEρ
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hle
    linarith [entropy_nonneg hSe_dens]
  have hne : ∀ K : ℕ, {x | ∃ ρ : Matrix (Fin K → a) (Fin K → a) ℂ,
      IsDensity ρ ∧ x = coherentInfo ρ (tensorPow K χ)}.Nonempty := by
    intro K
    obtain ⟨a₀⟩ := ‹Nonempty a›
    let ψ : (Fin K → a) → ℂ := fun f => if f = fun _ => a₀ then 1 else 0
    have hψ : IsUnitVec ψ := by simp [IsUnitVec, dotProduct, ψ]
    exact ⟨_, proj ψ, ⟨proj_posSemidef ψ, by rw [trace_proj, hψ]⟩, rfl⟩
  -- For any ρ₁ on Fin M → a and ρ₂ on Fin N → a, build ρ = reindex (ρ₁ ⊗ ρ₂) on Fin (M + N) → a
  have hpair : ∀ (ρ₁ : Matrix (Fin M → a) (Fin M → a) ℂ) (ρ₂ : Matrix (Fin N → a) (Fin N → a) ℂ),
      IsDensity ρ₁ → IsDensity ρ₂ →
      coherentInfo ρ₁ (tensorPow M χ) + coherentInfo ρ₂ (tensorPow N χ) ≤
        capUnitaryN χ (M + N) := by
    intro ρ₁ ρ₂ hρ₁ hρ₂
    let eIdx : Fin (M + N) ≃ Fin M ⊕ Fin N := finSumFinEquiv.symm
    let eA : (Fin (M + N) → a) ≃ (Fin M → a) × (Fin N → a) :=
      (Equiv.arrowCongr eIdx (Equiv.refl a)).trans (Equiv.sumArrowEquivProdArrow _ _ a)
    let eB : (Fin (M + N) → b) ≃ (Fin M → b) × (Fin N → b) :=
      (Equiv.arrowCongr eIdx (Equiv.refl b)).trans (Equiv.sumArrowEquivProdArrow _ _ b)
    let ρ : Matrix (Fin (M + N) → a) (Fin (M + N) → a) ℂ :=
      Matrix.reindex eA.symm eA.symm (tensorState ρ₁ ρ₂)
    have hT_dens : IsDensity (tensorState ρ₁ ρ₂) := by
      have hH₁ := hρ₁.1.isHermitian
      have hH₂ := hρ₂.1.isHermitian
      let u : (Fin M → a) × (Fin N → a) → (Fin M → a) × (Fin N → a) → ℂ := fun p q =>
        (hH₁.eigenvectorBasis p.1).ofLp q.1 * (hH₂.eigenvectorBasis p.2).ofLp q.2
      have hAB : tensorState ρ₁ ρ₂ =
          ∑ p, ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ) • proj (u p) := by
        ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
        have h1 := congr_fun (congr_fun (spectral_sum hH₁) x₁) x₂
        have h2 := congr_fun (congr_fun (spectral_sum hH₂) y₁) y₂
        simp only [tensorState, kroneckerMap_apply, h1, h2, Matrix.sum_apply, Matrix.smul_apply,
          proj, vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type, Finset.sum_mul,
          Finset.mul_sum, Complex.ofReal_mul, smul_eq_mul, u, star_mul']
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      refine ⟨?_, ?_⟩
      · rw [hAB]
        exact posSemidef_sum Finset.univ _ fun p _ =>
          real_smul_posSemidef (proj_posSemidef _)
            (mul_nonneg (hρ₁.1.eigenvalues_nonneg p.1) (hρ₂.1.eigenvalues_nonneg p.2))
      · have htr : (tensorState ρ₁ ρ₂).trace = ρ₁.trace * ρ₂.trace := by
          simp only [Matrix.trace, Matrix.diag, tensorState, kroneckerMap_apply,
            Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [htr, hρ₁.2, hρ₂.2, mul_one]
    have hρ_dens : IsDensity ρ := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x => ?_⟩
        · ext p q
          have := congr_fun (congr_fun hT_dens.1.isHermitian.eq (eA p)) (eA q)
          simpa [ρ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using this
        · have hdot : star x ⬝ᵥ (ρ *ᵥ x) =
              star (x ∘ eA.symm) ⬝ᵥ (tensorState ρ₁ ρ₂ *ᵥ (x ∘ eA.symm)) := by
            simp only [ρ, dotProduct, mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
              Pi.star_apply, Function.comp_apply]
            rw [← eA.symm.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; rw [← eA.symm.sum_comp]; refine Finset.sum_congr rfl fun j _ => by simp
          rw [hdot]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT_dens.1).2 _
      · rw [← hT_dens.2]
        simp only [ρ, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact eA.sum_comp (fun p => tensorState ρ₁ ρ₂ p p)
    have hMN := isChannel_tensorPow (M + N) hχ
    have hM := isChannel_tensorPow M hχ
    have hN := isChannel_tensorPow N hχ
    -- Show `reindex eB eB (tensorPow (M + N) χ ρ) = tensorState (tensorPow M χ ρ₁) (tensorPow N χ ρ₂)`
    have h_out : Matrix.reindex eB eB (tensorPow (M + N) χ ρ) =
        tensorState (tensorPow M χ ρ₁) (tensorPow N χ ρ₂) := by
      ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPow_apply, tensorState,
        kroneckerMap_apply]
      rw [← eA.symm.sum_comp]
      simp_rw [← eA.symm.sum_comp, Fintype.sum_prod_type]
      have hprod_split : ∀ (x₁ y₁ : Fin M → a) (x₂ y₂ : Fin N → a),
          ∏ i : Fin (M + N), χ (Matrix.single (eA.symm (x₁, x₂) i) (eA.symm (y₁, y₂) i) 1)
            (eB.symm (u₁, u₂) i) (eB.symm (v₁, v₂) i) =
          (∏ i : Fin M, χ (Matrix.single (x₁ i) (y₁ i) 1) (u₁ i) (v₁ i)) *
          (∏ j : Fin N, χ (Matrix.single (x₂ j) (y₂ j) 1) (u₂ j) (v₂ j)) := by
        intro x₁ y₁ x₂ y₂
        rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [eA, eB, eIdx]
        · refine Finset.prod_congr rfl fun j _ => ?_
          simp [eA, eB, eIdx]
      simp_rw [hprod_split]
      have hρ_eval : ∀ (x₁ y₁ : Fin M → a) (x₂ y₂ : Fin N → a),
          ρ (eA.symm (x₁, x₂)) (eA.symm (y₁, y₂)) = ρ₁ x₁ y₁ * ρ₂ x₂ y₂ := by
        intro x₁ y₁ x₂ y₂
        simp [ρ, tensorState, kroneckerMap_apply]
      simp_rw [hρ_eval, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun y₂ _ => by ring
    -- Similarly for `idTensor _ (tensorPow (M + N) χ) (purificationProj ρ)`
    have hsqrt_ρ : cfc Real.sqrt ρ =
        Matrix.reindex eA.symm eA.symm (tensorState (cfc Real.sqrt ρ₁) (cfc Real.sqrt ρ₂)) := by
      have hT := cfc_sqrt_tensorState hρ₁.1 hρ₂.1
      rw [← hT]
      let hM := hT_dens.1.isHermitian
      let u : (Fin M → a) × (Fin N → a) → (Fin (M + N) → a) → ℂ :=
        fun k x => (hM.eigenvectorBasis k).ofLp (eA x)
      have hu : ∀ k ∈ Finset.univ, ∀ l ∈ Finset.univ, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
        intro k _ l _
        have hdot : star (u k) ⬝ᵥ u l =
            star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp := by
          simp only [dotProduct, Pi.star_apply, u]
          exact eA.sum_comp (fun x =>
            star ((hM.eigenvectorBasis k).ofLp x) * (hM.eigenvectorBasis l).ofLp x)
        rw [hdot, eigenvector_orthonormal hM k l]
      have hρ_eq : ρ = ∑ k, (hM.eigenvalues k : ℂ) • proj (u k) := by
        ext x y
        have := congr_fun (congr_fun (spectral_sum hM) (eA x)) (eA y)
        simpa [ρ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
          proj, vecMulVec_apply, Pi.star_apply, u] using this
      rw [hρ_eq, cfc_of_orthonormal_expansion Finset.univ hM.eigenvalues u hu Real.sqrt Real.sqrt_zero]
      ext x y
      have := congr_fun (congr_fun (cfc_spectral_sum hM Real.sqrt) (eA x)) (eA y)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        proj, vecMulVec_apply, Pi.star_apply, u] using this.symm
    let eRB : (Fin (M + N) → a) × (Fin (M + N) → b) ≃
        ((Fin M → a) × (Fin M → b)) × ((Fin N → a) × (Fin N → b)) :=
      (Equiv.prodCongr eA eB).trans (Equiv.prodProdProdComm _ _ _ _)
    have h_id_out : Matrix.reindex eRB eRB
        (idTensor (Fin (M + N) → a) (tensorPow (M + N) χ) (purificationProj ρ)) =
        tensorState (idTensor (Fin M → a) (tensorPow M χ) (purificationProj ρ₁))
          (idTensor (Fin N → a) (tensorPow N χ) (purificationProj ρ₂)) := by
      ext ⟨⟨r₁, u₁⟩, ⟨r₂, u₂⟩⟩ ⟨⟨s₁, v₁⟩, ⟨s₂, v₂⟩⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, idTensor, tensorState,
        kroneckerMap_apply, eRB, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
        Prod.map_apply]
      change tensorPow (M + N) χ
          (Matrix.of fun k l => purificationProj ρ (eA.symm (r₁, r₂), k) (eA.symm (s₁, s₂), l))
          (eB.symm (u₁, u₂)) (eB.symm (v₁, v₂)) =
        tensorPow M χ (Matrix.of fun k l => purificationProj ρ₁ (r₁, k) (s₁, l)) u₁ v₁ *
        tensorPow N χ (Matrix.of fun k l => purificationProj ρ₂ (r₂, k) (s₂, l)) u₂ v₂
      rw [tensorPow_apply, tensorPow_apply, tensorPow_apply]
      simp only [Matrix.of_apply]
      rw [← eA.symm.sum_comp]
      simp_rw [← eA.symm.sum_comp, Fintype.sum_prod_type]
      have hpur_split : ∀ (x₁ y₁ : Fin M → a) (x₂ y₂ : Fin N → a),
          purificationProj ρ (eA.symm (r₁, r₂), eA.symm (x₁, x₂))
            (eA.symm (s₁, s₂), eA.symm (y₁, y₂)) =
          purificationProj ρ₁ (r₁, x₁) (s₁, y₁) * purificationProj ρ₂ (r₂, x₂) (s₂, y₂) := by
        intro x₁ y₁ x₂ y₂
        simp only [purificationProj, purification, vecMulVec_apply, hsqrt_ρ, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply, tensorState,
          kroneckerMap_apply, Pi.star_apply, star_mul']
        ring
      have hprod_split : ∀ (x₁ y₁ : Fin M → a) (x₂ y₂ : Fin N → a),
          ∏ i : Fin (M + N), χ (Matrix.single (eA.symm (x₁, x₂) i) (eA.symm (y₁, y₂) i) 1)
            (eB.symm (u₁, u₂) i) (eB.symm (v₁, v₂) i) =
          (∏ i : Fin M, χ (Matrix.single (x₁ i) (y₁ i) 1) (u₁ i) (v₁ i)) *
          (∏ j : Fin N, χ (Matrix.single (x₂ j) (y₂ j) 1) (u₂ j) (v₂ j)) := by
        intro x₁ y₁ x₂ y₂
        rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by simp [eA, eB, eIdx]
        · exact Finset.prod_congr rfl fun j _ => by simp [eA, eB, eIdx]
      simp_rw [hpur_split, hprod_split, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₂ _ =>
        Finset.sum_congr rfl fun y₂ _ => by ring
    have hD_out1 : IsDensity (tensorPow M χ ρ₁) :=
      ⟨isChannel_posSemidef hM hρ₁.1, by rw [isChannel_trace hM, hρ₁.2]⟩
    have hD_out2 : IsDensity (tensorPow N χ ρ₂) :=
      ⟨isChannel_posSemidef hN hρ₂.1, by rw [isChannel_trace hN, hρ₂.2]⟩
    have hD_out : IsDensity (tensorPow (M + N) χ ρ) :=
      ⟨isChannel_posSemidef hMN hρ_dens.1, by rw [isChannel_trace hMN, hρ_dens.2]⟩
    have hD_id1 : IsDensity (idTensor (Fin M → a) (tensorPow M χ) (purificationProj ρ₁)) :=
      ⟨isChannel_posSemidef (isChannel_idTensor hM) (isDensity_purificationProj hρ₁).1,
       by rw [isChannel_trace (isChannel_idTensor hM), (isDensity_purificationProj hρ₁).2]⟩
    have hD_id2 : IsDensity (idTensor (Fin N → a) (tensorPow N χ) (purificationProj ρ₂)) :=
      ⟨isChannel_posSemidef (isChannel_idTensor hN) (isDensity_purificationProj hρ₂).1,
       by rw [isChannel_trace (isChannel_idTensor hN), (isDensity_purificationProj hρ₂).2]⟩
    have hD_id : IsDensity (idTensor (Fin (M + N) → a) (tensorPow (M + N) χ) (purificationProj ρ)) :=
      ⟨isChannel_posSemidef (isChannel_idTensor hMN) (isDensity_purificationProj hρ_dens).1,
       by rw [isChannel_trace (isChannel_idTensor hMN), (isDensity_purificationProj hρ_dens).2]⟩
    have hci_eq : coherentInfo ρ (tensorPow (M + N) χ) =
        coherentInfo ρ₁ (tensorPow M χ) + coherentInfo ρ₂ (tensorPow N χ) := by
      unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
      rw [hD_out.2, hD_id.2, hD_out1.2, hD_id1.2, hD_out2.2, hD_id2.2, inv_one, one_smul, one_smul,
        one_smul, one_smul, one_smul, one_smul]
      rw [← entropy_reindex eB hD_out.1.isHermitian, h_out, entropy_tensorState hD_out1 hD_out2,
        ← entropy_reindex eRB hD_id.1.isHermitian, h_id_out, entropy_tensorState hD_id1 hD_id2]
      ring
    rw [← hci_eq]
    exact le_csSup (hbdd (M + N)) ⟨ρ, hρ_dens, rfl⟩
  -- Take suprema over ρ₁ and ρ₂
  unfold capUnitaryN
  have h1 : ∀ y ∈ {x | ∃ ρ₂ : Matrix (Fin N → a) (Fin N → a) ℂ,
      IsDensity ρ₂ ∧ x = coherentInfo ρ₂ (tensorPow N χ)},
      sSup {x | ∃ ρ₁ : Matrix (Fin M → a) (Fin M → a) ℂ,
        IsDensity ρ₁ ∧ x = coherentInfo ρ₁ (tensorPow M χ)} + y ≤
      capUnitaryN χ (M + N) := by
    rintro y ⟨ρ₂, hρ₂, rfl⟩
    have hle : sSup {x | ∃ ρ₁ : Matrix (Fin M → a) (Fin M → a) ℂ,
        IsDensity ρ₁ ∧ x = coherentInfo ρ₁ (tensorPow M χ)} ≤
        capUnitaryN χ (M + N) - coherentInfo ρ₂ (tensorPow N χ) := by
      refine csSup_le (hne M) ?_
      rintro x ⟨ρ₁, hρ₁, rfl⟩
      linarith [hpair ρ₁ ρ₂ hρ₁ hρ₂]
    linarith
  have h2 : sSup {x | ∃ ρ₂ : Matrix (Fin N → a) (Fin N → a) ℂ,
      IsDensity ρ₂ ∧ x = coherentInfo ρ₂ (tensorPow N χ)} ≤
      capUnitaryN χ (M + N) - sSup {x | ∃ ρ₁ : Matrix (Fin M → a) (Fin M → a) ℂ,
        IsDensity ρ₁ ∧ x = coherentInfo ρ₁ (tensorPow M χ)} := by
    refine csSup_le (hne N) ?_
    intro y hy
    linarith [h1 y hy]
  unfold capUnitaryN at h2
  linarith

private lemma fekete_superadditive {c : ℕ → ℝ} (hnn : ∀ n, 0 ≤ c n)
    (hsup : ∀ m n, c m + c n ≤ c (m + n)) {B : ℝ} (hbdd : ∀ n, 1 ≤ n → c n / n ≤ B) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => c n / n) atTop (𝓝 L) ∧ ∀ n : ℕ, 1 ≤ n → c n / n ≤ L := by
  let S : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = c n / n}
  have hSne : S.Nonempty := ⟨c 1 / 1, 1, le_rfl, by simp⟩
  have hSbdd : BddAbove S := ⟨B, by rintro x ⟨n, hn, rfl⟩; exact hbdd n hn⟩
  let L : ℝ := sSup S
  have hle : ∀ n : ℕ, 1 ≤ n → c n / n ≤ L := fun n hn => le_csSup hSbdd ⟨n, hn, rfl⟩
  have hmul_sup : ∀ q m : ℕ, (q : ℝ) * c m ≤ c (q * m) := by
    intro q m
    induction q with
    | zero => simp [hnn 0]
    | succ q ih =>
      rw [Nat.succ_mul]
      have := hsup (q * m) m
      push_cast; linarith
  refine ⟨L, ?_, hle⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ x ∈ S, L - ε / 2 < x := exists_lt_of_lt_csSup hSne (by linarith)
  rcases hex with ⟨_, ⟨m, hm, rfl⟩, hcm⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcm_nn : 0 ≤ c m / m := div_nonneg (hnn m) (le_of_lt hm_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) * (c m / m + 1) / (ε / 2))
  refine ⟨max m (max N₀ 1), fun n hn => ?_⟩
  have hn_ge_m : m ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_N0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let q := n / m
  let r := n % m
  have hdiv : q * m + r = n := by rw [mul_comm]; exact Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n (by omega)
  have hcn_ge : (q : ℝ) * c m ≤ c n := by
    have h1 := hmul_sup q m
    have h2 := hsup (q * m) r
    rw [hdiv] at h2
    linarith [hnn r]
  have hcn_div : (1 - (m : ℝ) / (n : ℝ)) * (c m / m) ≤ c n / n := by
    have hqm : (n : ℝ) - (m : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
      have : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr_lt
      linarith
    have hstep1 : ((n : ℝ) - (m : ℝ)) * (c m / m) ≤ (q : ℝ) * c m := by
      calc ((n : ℝ) - (m : ℝ)) * (c m / m)
          ≤ ((q : ℝ) * (m : ℝ)) * (c m / m) := mul_le_mul_of_nonneg_right hqm hcm_nn
        _ = (q : ℝ) * c m := by field_simp [ne_of_gt hm_pos]
    have hstep2 : ((n : ℝ) - (m : ℝ)) * (c m / m) / (n : ℝ) ≤ c n / (n : ℝ) :=
      div_le_div_of_nonneg_right (le_trans hstep1 hcn_ge) (le_of_lt hn_pos)
    have heq : ((n : ℝ) - (m : ℝ)) * (c m / m) / (n : ℝ) = (1 - (m : ℝ) / (n : ℝ)) * (c m / m) := by
      field_simp [ne_of_gt hn_pos]
    rwa [heq] at hstep2
  have hsmall : (m : ℝ) / (n : ℝ) * (c m / m) < ε / 2 := by
    have hn_gt : (m : ℝ) * (c m / m + 1) / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn_ge_N0)
    have h1 : (m : ℝ) * (c m / m + 1) < (ε / 2) * (n : ℝ) := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)] at hn_gt
      linarith
    have h2 : (m : ℝ) * (c m / m) < (ε / 2) * (n : ℝ) := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
    exact h2
  rw [Real.dist_eq, abs_lt]
  have hupper := hle n hn1
  constructor
  · linarith
  · linarith

private lemma bernoulli_pow {k : ℕ} {x : ℝ} (hx1 : x ≤ 1) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [sq_nonneg x]
    linarith

private lemma negMulLog_sum_pi {c : Type} [Fintype c] [DecidableEq c]
    (lam : c → ℝ) (hsum : ∑ x : c, lam x = 1) (k : ℕ) :
    ∑ f : Fin k → c, Real.negMulLog (∏ i : Fin k, lam (f i)) =
      (k : ℝ) * ∑ x : c, Real.negMulLog (lam x) := by
  have hmul : ∀ x y : ℝ, Real.negMulLog (x * y) = x * Real.negMulLog y + y * Real.negMulLog x := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp only [Real.negMulLog]; rw [Real.log_mul hx hy]; ring
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Fin (k + 1) → c) ≃ c × (Fin k → c) := (Fin.consEquiv (fun _ => c)).symm
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    have hcons : ∀ (x : c) (g : Fin k → c),
        ∏ i : Fin (k + 1), lam (e.symm (x, g) i) = lam x * ∏ i : Fin k, lam (g i) := by
      intro x g; rw [Fin.prod_univ_succ]; simp [e]
    have hprod_sum : ∑ g : Fin k → c, ∏ i : Fin k, lam (g i) = 1 := by
      rw [← Fintype.prod_sum]; simp [hsum]
    simp_rw [hcons, hmul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ih,
      hprod_sum, hsum]
    push_cast; ring

private lemma entFidelity_kraus {c : Type} [Fintype c] [DecidableEq c]
    {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) {F : Op c c}
    {k : ℕ} {K : Fin k → Matrix c c ℂ} (hK_eq : ∀ X, F X = ∑ i, K i * X * (K i)ᴴ)
    (hK_tp : ∑ i, (K i)ᴴ * K i = 1) :
    entFidelity ρ F = ∑ i : Fin k, Complex.normSq (K i * ρ).trace := by
  have htr : (F ρ).trace = 1 := by rw [isChannel_trace ⟨k, K, hK_eq, hK_tp⟩, hρ.2]
  have hF_single : ∀ j j' l l' : c,
      F (Matrix.single j j' 1) l l' = ∑ i : Fin k, K i l j * star (K i l' j') := by
    intro j j' l l'; rw [hK_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single j]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro v _ hv
      have h0 : ∑ u : c, K i l u * (if j = u ∧ j' = v then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j') h
  unfold entFidelity
  rw [htr, Complex.one_re, div_one]
  have hnum : (∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c,
      ρ j l * star (ρ j' l') * F (Matrix.single j j' 1) l l') =
      ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
    simp_rw [hF_single, Finset.mul_sum]
    calc ∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c, ∑ i : Fin k,
          ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
        = ∑ i : Fin k, ∑ l : c, ∑ j : c, ∑ l' : c, ∑ j' : c,
          (K i l j * ρ j l) * (star (K i l' j') * star (ρ j' l')) := by
            trans ∑ j, ∑ l, ∑ j', ∑ i, ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j' _ => Finset.sum_comm
            trans ∑ j, ∑ l, ∑ i, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
            trans ∑ j, ∑ i, ∑ l, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
  rw [hnum, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma tensor_amplify_noEnc {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (χ : Op a b) (hχ : IsChannel χ) (N k : ℕ)
    (ρ : Matrix (Fin N → a) (Fin N → a) ℂ) (hρ : IsDensity ρ)
    (D : Op (Fin N → b) (Fin N → a)) (hD : IsChannel D) :
    ∃ (ρk : Matrix (Fin (k * N) → a) (Fin (k * N) → a) ℂ)
      (Dk : Op (Fin (k * N) → b) (Fin (k * N) → a)),
      IsDensity ρk ∧ IsChannel Dk ∧
      entropy ρk = (k : ℝ) * entropy ρ ∧
      entFidelity ρk (Dk ∘ tensorPow (k * N) χ) =
        (entFidelity ρ (D ∘ tensorPow N χ)) ^ k := by
  let eIdx : Fin (k * N) ≃ Fin k × Fin N := finProdFinEquiv.symm
  let eA : (Fin (k * N) → a) ≃ (Fin k → (Fin N → a)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl a)).trans (Equiv.curry (Fin k) (Fin N) a)
  let eB : (Fin (k * N) → b) ≃ (Fin k → (Fin N → b)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl b)).trans (Equiv.curry (Fin k) (Fin N) b)
  let ρk : Matrix (Fin (k * N) → a) (Fin (k * N) → a) ℂ :=
    fun x y => ∏ m : Fin k, ρ (eA x m) (eA y m)
  have hH := hρ.1.isHermitian
  let v : (Fin N → a) → (Fin N → a) → ℂ := fun j => (hH.eigenvectorBasis j).ofLp
  let lam : (Fin N → a) → ℝ := hH.eigenvalues
  let lamK : (Fin k → (Fin N → a)) → ℝ := fun f => ∏ m : Fin k, lam (f m)
  let vK : (Fin k → (Fin N → a)) → ((Fin (k * N) → a) → ℂ) :=
    fun f x => ∏ m : Fin k, v (f m) (eA x m)
  have hvK_ortho : ∀ f ∈ Finset.univ, ∀ g ∈ Finset.univ,
      star (vK f) ⬝ᵥ vK g = if f = g then 1 else 0 := by
    intro f _ g _
    simp only [dotProduct, Pi.star_apply, vK]
    rw [← Equiv.sum_comp eA.symm]
    have h1 : ∀ y : Fin k → (Fin N → a),
        star (∏ m : Fin k, v (f m) (eA (eA.symm y) m)) *
          (∏ m : Fin k, v (g m) (eA (eA.symm y) m)) =
        ∏ m : Fin k, (star (v (f m) (y m)) * v (g m) (y m)) := by
      intro y; simp only [Equiv.apply_symm_apply, star_prod, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun m z => star (v (f m) z) * v (g m) z)]
    have heach : ∀ m : Fin k, ∑ z : Fin N → a, star (v (f m) z) * v (g m) z =
        if f m = g m then 1 else 0 := fun m => eigenvector_orthonormal hH (f m) (g m)
    simp_rw [heach]
    by_cases hfg : f = g
    · subst hfg; simp
    · rw [if_neg hfg]
      have hex : ∃ m : Fin k, f m ≠ g m := by by_contra h; push Not at h; exact hfg (funext h)
      obtain ⟨m, hm⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
  have hρk_decomp : ρk = ∑ f ∈ Finset.univ, (lamK f : ℂ) • proj (vK f) := by
    ext x y
    simp only [ρk, Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, lamK, vK, Complex.ofReal_prod, star_prod]
    have hspec : ∀ m : Fin k, ρ (eA x m) (eA y m) =
        ∑ j : Fin N → a, (lam j : ℂ) * (v j (eA x m) * star (v j (eA y m))) := by
      intro m
      have := congr_fun (congr_fun (spectral_sum hH) (eA x m)) (eA y m)
      simpa [Matrix.sum_apply, Matrix.smul_apply, proj, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, lam, v] using this
    simp_rw [hspec, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [Finset.prod_mul_distrib]
  have hlam_sum : ∑ j : Fin N → a, lam j = 1 := by
    rw [sum_eigenvalues_eq_trace_re hH, hρ.2]; simp
  have hρk_dens : IsDensity ρk := by
    refine ⟨?_, ?_⟩
    · rw [hρk_decomp]
      exact posSemidef_sum Finset.univ _ fun f _ =>
        real_smul_posSemidef (proj_posSemidef _)
          (Finset.prod_nonneg fun m _ => hρ.1.eigenvalues_nonneg (f m))
    · rw [hρk_decomp, Matrix.trace_sum]
      have htr : ∑ f : Fin k → (Fin N → a), ((lamK f : ℂ) • proj (vK f)).trace =
          ((∑ f : Fin k → (Fin N → a), lamK f : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.trace_smul, trace_proj, hvK_ortho f (Finset.mem_univ f) f (Finset.mem_univ f)]
        simp
      rw [htr]
      have hsumK : ∑ f : Fin k → (Fin N → a), lamK f = 1 := by
        simp only [lamK, ← Fintype.prod_sum, hlam_sum, Finset.prod_const_one]
      rw [hsumK, Complex.ofReal_one]
  have hρk_ent : entropy ρk = (k : ℝ) * entropy ρ := by
    rw [hρk_decomp, entropy_of_orthonormal_expansion Finset.univ lamK vK hvK_ortho,
      negMulLog_sum_pi lam hlam_sum k, entropy_eq_sum_eigenvalues hH, mul_div_assoc]
  let liftKraus : ∀ {c₁ c₂ d₁ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
      [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
      (ec : c₁ ≃ (Fin k → c₂)) (ed : d₁ ≃ (Fin k → d₂))
      {m : ℕ} (M : Fin m → Matrix d₂ c₂ ℂ),
      (Fin k → Fin m) → Matrix d₁ c₁ ℂ :=
    fun {_ _ _ _} _ _ _ _ _ _ _ _ ec ed {_} M f u v => ∏ i : Fin k, M (f i) (ed u i) (ec v i)
  have hlift_tp : ∀ {c₁ c₂ d₁ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
      [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
      (ec : c₁ ≃ (Fin k → c₂)) (ed : d₁ ≃ (Fin k → d₂))
      {m : ℕ} (M : Fin m → Matrix d₂ c₂ ℂ),
      (∑ j : Fin m, (M j)ᴴ * M j = 1) →
      ∑ f : Fin k → Fin m, (liftKraus ec ed M f)ᴴ * liftKraus ec ed M f = 1 := by
    intro c₁ c₂ d₁ d₂ _ _ _ _ _ _ _ _ ec ed m M htp
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [liftKraus]
    have h1 : ∀ f : Fin k → Fin m, ∑ u : d₁,
        star (∏ i : Fin k, M (f i) (ed u i) (ec x i)) * (∏ i : Fin k, M (f i) (ed u i) (ec y i)) =
        ∏ i : Fin k, ∑ z : d₂, star (M (f i) z (ec x i)) * M (f i) z (ec y i) := by
      intro f
      rw [← Equiv.sum_comp ed.symm, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun g _ => by
        simp only [Equiv.apply_symm_apply, star_prod, Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i j => ∑ z : d₂, star (M j z (ec x i)) * M j z (ec y i))]
    have htp_e : ∀ i : Fin k, ∑ j : Fin m, ∑ z : d₂, star (M j z (ec x i)) * M j z (ec y i) =
        if ec x i = ec y i then 1 else 0 := by
      intro i
      have := congr_fun (congr_fun htp (ec x i)) (ec y i)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hne : ec x ≠ ec y := fun h => hxy (ec.injective h)
      have hex : ∃ i : Fin k, ec x i ≠ ec y i := by by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  obtain ⟨mD, KD, hKD_eq, hKD_tp⟩ := hD
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eD := (Fintype.equivFin (Fin k → Fin mD)).symm
  let Dk : Op (Fin (k * N) → b) (Fin (k * N) → a) :=
    fun X => ∑ idx : Fin (Fintype.card (Fin k → Fin mD)),
      liftKraus eB eA KD (eD idx) * X * (liftKraus eB eA KD (eD idx))ᴴ
  have hDk_chan : IsChannel Dk :=
    ⟨_, _, fun _ => rfl, by
      rw [Equiv.sum_comp eD (fun f => (liftKraus eB eA KD f)ᴴ * liftKraus eB eA KD f)]
      exact hlift_tp eB eA KD hKD_tp⟩
  let KχN : (Fin N → Fin mχ) → Matrix (Fin N → b) (Fin N → a) ℂ :=
    fun f u v => ∏ r : Fin N, Kχ (f r) (u r) (v r)
  have hKχ_single : ∀ (x y : a) (u v : b),
      χ (Matrix.single x y 1) u v = ∑ j : Fin mχ, Kχ j u x * star (Kχ j v y) := by
    intro x y u v; rw [hKχ_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro c _ hc
      have h0 : ∑ r : a, Kχ j u r * (if x = r ∧ y = c then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hχN_kraus : ∀ X, tensorPow N χ X = ∑ f : Fin N → Fin mχ, KχN f * X * (KχN f)ᴴ := by
    intro X; ext u v; rw [tensorPow_apply]
    have hprod : ∀ x y : Fin N → a,
        ∏ r : Fin N, χ (Matrix.single (x r) (y r) 1) (u r) (v r) =
        ∑ f : Fin N → Fin mχ, KχN f u x * star (KχN f v y) := by
      intro x y; simp_rw [hKχ_single]; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => by
        simp only [KχN, Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc ∑ x, ∑ y, ∑ f, X x y * (KχN f u x * star (KχN f v y))
        = ∑ x, ∑ f, ∑ y, X x y * (KχN f u x * star (KχN f v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f, ∑ x, ∑ y, X x y * (KχN f u x * star (KχN f v y)) :=
          Finset.sum_comm
      _ = ∑ f, ∑ y, (∑ x, KχN f u x * X x y) * star (KχN f v y) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hχN_tp : ∑ f : Fin N → Fin mχ, (KχN f)ᴴ * KχN f = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [KχN]
    have h1 : ∀ f : Fin N → Fin mχ, ∑ u : Fin N → b,
        star (∏ r : Fin N, Kχ (f r) (u r) (x r)) * (∏ r : Fin N, Kχ (f r) (u r) (y r)) =
        ∏ r : Fin N, ∑ u_r : b, star (Kχ (f r) u_r (x r)) * Kχ (f r) u_r (y r) := by
      intro f; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun r j => ∑ u_r : b, star (Kχ j u_r (x r)) * Kχ j u_r (y r))]
    have htp_e : ∀ r : Fin N, ∑ j : Fin mχ, ∑ u_r : b, star (Kχ j u_r (x r)) * Kχ j u_r (y r) =
        if x r = y r then 1 else 0 := by
      intro r
      have := congr_fun (congr_fun hKχ_tp (x r)) (y r)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ r : Fin N, x r ≠ y r := by by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨r, hr⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  let eχN := (Fintype.equivFin (Fin N → Fin mχ)).symm
  let KχN_fin : Fin (Fintype.card (Fin N → Fin mχ)) → Matrix (Fin N → b) (Fin N → a) ℂ :=
    fun idx => KχN (eχN idx)
  have hχkN_kraus : ∀ X, tensorPow (k * N) χ X =
      ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
        liftKraus eA eB KχN_fin f * X * (liftKraus eA eB KχN_fin f)ᴴ := by
    intro X; ext u v; rw [tensorPow_apply]
    let eF : (Fin (k * N) → Fin mχ) ≃ (Fin k → Fin (Fintype.card (Fin N → Fin mχ))) :=
      ((Equiv.arrowCongr eIdx (Equiv.refl (Fin mχ))).trans (Equiv.curry (Fin k) (Fin N) (Fin mχ))).trans
        (Equiv.arrowCongr (Equiv.refl (Fin k)) (Fintype.equivFin (Fin N → Fin mχ)))
    have hprod : ∀ x y : Fin (k * N) → a,
        ∏ t : Fin (k * N), χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ f : Fin k → Fin (Fintype.card (Fin N → Fin mχ)),
          liftKraus eA eB KχN_fin f u x * star (liftKraus eA eB KχN_fin f v y) := by
      intro x y; simp_rw [hKχ_single]; rw [Fintype.prod_sum, ← Equiv.sum_comp eF.symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      have hL : ∏ t : Fin (k * N), Kχ (eF.symm f t) (u t) (x t) =
          liftKraus eA eB KχN_fin f u x := by
        simp only [liftKraus, KχN_fin, KχN]
        rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
        have h1 : eF.symm f (eIdx.symm (i, r)) = eχN (f i) r := by
          simp [eF, eχN, Equiv.arrowCongr, Equiv.curry]
        have h2 : eB u i r = u (eIdx.symm (i, r)) := by simp [eB, Equiv.arrowCongr, Equiv.curry]
        have h3 : eA x i r = x (eIdx.symm (i, r)) := by simp [eA, Equiv.arrowCongr, Equiv.curry]
        rw [h1, h2, h3]
      have hR : ∏ t : Fin (k * N), Kχ (eF.symm f t) (v t) (y t) =
          liftKraus eA eB KχN_fin f v y := by
        simp only [liftKraus, KχN_fin, KχN]
        rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
        have h1 : eF.symm f (eIdx.symm (i, r)) = eχN (f i) r := by
          simp [eF, eχN, Equiv.arrowCongr, Equiv.curry]
        have h2 : eB v i r = v (eIdx.symm (i, r)) := by simp [eB, Equiv.arrowCongr, Equiv.curry]
        have h3 : eA y i r = y (eIdx.symm (i, r)) := by simp [eA, Equiv.arrowCongr, Equiv.curry]
        rw [h1, h2, h3]
      rw [hL, ← star_prod, hR]
    simp_rw [hprod, Finset.mul_sum]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    calc ∑ x, ∑ y, ∑ f, X x y * (liftKraus eA eB KχN_fin f u x * star (liftKraus eA eB KχN_fin f v y))
        = ∑ x, ∑ f, ∑ y, X x y * (liftKraus eA eB KχN_fin f u x * star (liftKraus eA eB KχN_fin f v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f, ∑ x, ∑ y, X x y * (liftKraus eA eB KχN_fin f u x * star (liftKraus eA eB KχN_fin f v y)) :=
          Finset.sum_comm
      _ = ∑ f, ∑ y, (∑ x, liftKraus eA eB KχN_fin f u x * X x y) * star (liftKraus eA eB KχN_fin f v y) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  let I₁ := Fin mD × Fin (Fintype.card (Fin N → Fin mχ))
  let eI₁ := (Fintype.equivFin I₁).symm
  let Ktot : I₁ → Matrix (Fin N → a) (Fin N → a) ℂ := fun t => KD t.1 * KχN_fin t.2
  have hDC_eq : ∀ X, (D ∘ tensorPow N χ) X = ∑ t : I₁, Ktot t * X * (Ktot t)ᴴ := by
    intro X
    simp only [Function.comp_apply, hKD_eq, hχN_kraus, I₁, Fintype.sum_prod_type, Ktot]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [← Equiv.sum_comp eχN (fun f => KχN f * X * (KχN f)ᴴ), Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i₂ _ => by simp [KχN_fin, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDC_tp : ∑ t : I₁, (Ktot t)ᴴ * Ktot t = 1 := by
    simp only [I₁, Fintype.sum_prod_type, Ktot, Matrix.conjTranspose_mul]
    have hχN_fin_tp : ∑ i₂, (KχN_fin i₂)ᴴ * KχN_fin i₂ = 1 := by
      simp only [KχN_fin]; rw [Equiv.sum_comp eχN (fun f => (KχN f)ᴴ * KχN f)]; exact hχN_tp
    rw [Finset.sum_comm]
    calc ∑ i₂, ∑ i₁, (KχN_fin i₂)ᴴ * (KD i₁)ᴴ * (KD i₁ * KχN_fin i₂)
        = ∑ i₂, (KχN_fin i₂)ᴴ * (∑ i₁, (KD i₁)ᴴ * KD i₁) * KχN_fin i₂ := by
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun i₁ _ => by simp [Matrix.mul_assoc]
      _ = 1 := by simp_rw [hKD_tp, Matrix.mul_one]; exact hχN_fin_tp
  let Ktot_fin : Fin (Fintype.card I₁) → Matrix (Fin N → a) (Fin N → a) ℂ := fun i => Ktot (eI₁ i)
  have hlift_mul : ∀ (fD : Fin k → Fin mD) (fχ : Fin k → Fin (Fintype.card (Fin N → Fin mχ))),
      liftKraus eB eA KD fD * liftKraus eA eB KχN_fin fχ =
      liftKraus eA eA Ktot_fin (fun m => eI₁.symm (fD m, fχ m)) := by
    intro fD fχ; ext x y
    simp only [Matrix.mul_apply]
    simp only [liftKraus, Ktot_fin, Equiv.apply_symm_apply, Ktot, Matrix.mul_apply]
    rw [← Equiv.sum_comp eB.symm, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun g _ => by simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]
  let eAll := (Fintype.equivFin (Fin k → Fin (Fintype.card I₁))).symm
  have hDkχ_eq : ∀ X, (Dk ∘ tensorPow (k * N) χ) X =
      ∑ idx : Fin (Fintype.card (Fin k → Fin (Fintype.card I₁))),
        liftKraus eA eA Ktot_fin (eAll idx) * X * (liftKraus eA eA Ktot_fin (eAll idx))ᴴ := by
    intro X
    rw [Equiv.sum_comp eAll (fun f => liftKraus eA eA Ktot_fin f * X * (liftKraus eA eA Ktot_fin f)ᴴ)]
    let ePair : (Fin k → Fin mD) × (Fin k → Fin (Fintype.card (Fin N → Fin mχ))) ≃
        (Fin k → Fin (Fintype.card I₁)) :=
      { toFun := fun t m => eI₁.symm (t.1 m, t.2 m)
        invFun := fun f => (fun m => (eI₁ (f m)).1, fun m => (eI₁ (f m)).2)
        left_inv := fun ⟨fD, fχ⟩ => by simp
        right_inv := fun f => by ext m; simp }
    rw [← Equiv.sum_comp ePair]
    simp only [Function.comp_apply, Dk, hχkN_kraus]
    rw [Equiv.sum_comp eD (fun f => liftKraus eB eA KD f * _ * (liftKraus eB eA KD f)ᴴ)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fD _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun fχ _ => ?_
    have hmul := hlift_mul fD fχ
    simp only [ePair, Equiv.coe_fn_mk, ← hmul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hDkχ_tp : ∑ idx : Fin (Fintype.card (Fin k → Fin (Fintype.card I₁))),
      (liftKraus eA eA Ktot_fin (eAll idx))ᴴ * liftKraus eA eA Ktot_fin (eAll idx) = 1 := by
    rw [Equiv.sum_comp eAll (fun f => (liftKraus eA eA Ktot_fin f)ᴴ * liftKraus eA eA Ktot_fin f)]
    refine hlift_tp eA eA Ktot_fin ?_
    simp only [Ktot_fin]; rw [Equiv.sum_comp eI₁ (fun t => (Ktot t)ᴴ * Ktot t)]; exact hDC_tp
  have hKtot_fin_eq : ∀ X, (D ∘ tensorPow N χ) X = ∑ i, Ktot_fin i * X * (Ktot_fin i)ᴴ := by
    intro X; simp only [Ktot_fin]; rw [Equiv.sum_comp eI₁ (fun t => Ktot t * X * (Ktot t)ᴴ)]; exact hDC_eq X
  have hKtot_fin_tp : ∑ i, (Ktot_fin i)ᴴ * Ktot_fin i = 1 := by
    simp only [Ktot_fin]; rw [Equiv.sum_comp eI₁ (fun t => (Ktot t)ᴴ * Ktot t)]; exact hDC_tp
  have hfid_k : entFidelity ρk (Dk ∘ tensorPow (k * N) χ) =
      (entFidelity ρ (D ∘ tensorPow N χ)) ^ k := by
    rw [entFidelity_kraus hρk_dens hDkχ_eq hDkχ_tp, entFidelity_kraus hρ hKtot_fin_eq hKtot_fin_tp]
    rw [Equiv.sum_comp eAll (fun f => Complex.normSq (liftKraus eA eA Ktot_fin f * ρk).trace)]
    have htr_prod : ∀ f : Fin k → Fin (Fintype.card I₁),
        (liftKraus eA eA Ktot_fin f * ρk).trace = ∏ m : Fin k, (Ktot_fin (f m) * ρ).trace := by
      intro f
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      simp only [liftKraus, ρk]
      have h1 : ∀ x : Fin (k * N) → a, ∑ y : Fin (k * N) → a,
          (∏ m : Fin k, Ktot_fin (f m) (eA x m) (eA y m)) * (∏ m : Fin k, ρ (eA y m) (eA x m)) =
          ∏ m : Fin k, ∑ z : Fin N → a, Ktot_fin (f m) (eA x m) z * ρ z (eA x m) := by
        intro x; rw [← Equiv.sum_comp eA.symm, Fintype.prod_sum]
        exact Finset.sum_congr rfl fun g _ => by
          simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Equiv.sum_comp eA.symm, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun g _ => by simp only [Equiv.apply_symm_apply]
    simp_rw [htr_prod, map_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin (Fintype.card I₁)) =>
      Complex.normSq (Ktot_fin i * ρ).trace), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨ρk, Dk, hρk_dens, hDk_chan, hρk_ent, hfid_k⟩

end Eq6Proof

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (χ : Op a b) (hχ : IsChannel χ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => capUnitaryN χ N / N) atTop (𝓝 L) ∧
      (QESet χ).Nonempty ∧ BddAbove (QESet χ) ∧ QE χ ≤ L := by
  obtain ⟨hQE_ne, hQE_bdd, hNoEnc_ne, hNoEnc_bdd, hQE_eq⟩ := QCapNoEncoding.eq_5 χ hχ
  haveI : Nonempty b := by
    by_contra hb; rw [not_nonempty_iff] at hb
    obtain ⟨a₀⟩ := ‹Nonempty a›
    have hρ : IsDensity (proj (fun x : a => if x = a₀ then (1 : ℂ) else 0)) :=
      ⟨Eq6Proof.proj_posSemidef _, by simp [Eq6Proof.trace_proj, dotProduct]⟩
    have htr : (χ (proj (fun x : a => if x = a₀ then (1 : ℂ) else 0))).trace = 0 := by
      simp [Matrix.trace]
    rw [Eq6Proof.isChannel_trace hχ, hρ.2] at htr; exact one_ne_zero htr
  -- Fekete's lemma for `capUnitaryN χ`
  have hcap_bdd : ∀ K : ℕ, BddAbove {x | ∃ ρ : Matrix (Fin K → a) (Fin K → a) ℂ,
      IsDensity ρ ∧ x = coherentInfo ρ (tensorPow K χ)} := by
    intro K
    refine ⟨(K : ℝ) * Real.logb 2 (Fintype.card b), ?_⟩
    rintro x ⟨ρ, hρ, rfl⟩
    have hK := Eq6Proof.isChannel_tensorPow K hχ
    have hEρ : IsDensity (tensorPow K χ ρ) :=
      ⟨Eq6Proof.isChannel_posSemidef hK hρ.1, by rw [Eq6Proof.isChannel_trace hK, hρ.2]⟩
    have hSe_dens : IsDensity (idTensor (Fin K → a) (tensorPow K χ) (purificationProj ρ)) :=
      ⟨Eq6Proof.isChannel_posSemidef (Eq6Proof.isChannel_idTensor hK)
        (Eq6Proof.isDensity_purificationProj hρ).1,
       by rw [Eq6Proof.isChannel_trace (Eq6Proof.isChannel_idTensor hK),
         (Eq6Proof.isDensity_purificationProj hρ).2]⟩
    unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
    rw [hEρ.2, hSe_dens.2, inv_one, one_smul, one_smul]
    have hle := Eq6Proof.entropy_le_logb_card hEρ
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hle
    linarith [Eq6Proof.entropy_nonneg hSe_dens]
  have hcap_nn : ∀ K : ℕ, 0 ≤ capUnitaryN χ K := by
    intro K
    obtain ⟨a₀⟩ := ‹Nonempty a›
    let ψ : (Fin K → a) → ℂ := fun f => if f = fun _ => a₀ then 1 else 0
    have hψ : IsUnitVec ψ := by simp [IsUnitVec, dotProduct, ψ]
    have hρ : IsDensity (proj ψ) := ⟨Eq6Proof.proj_posSemidef ψ, by rw [Eq6Proof.trace_proj, hψ]⟩
    have h0 := Eq6Proof.coherentInfo_pure_zero hψ (Eq6Proof.isChannel_tensorPow K hχ)
    rw [← h0]
    exact le_csSup (hcap_bdd K) ⟨proj ψ, hρ, rfl⟩
  have hcap_div_bdd : ∀ K : ℕ, 1 ≤ K → capUnitaryN χ K / K ≤ Real.logb 2 (Fintype.card b) := by
    intro K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hKpos, mul_comm]
    refine csSup_le ?_ ?_
    · obtain ⟨a₀⟩ := ‹Nonempty a›
      let ψ : (Fin K → a) → ℂ := fun f => if f = fun _ => a₀ then 1 else 0
      have hψ : IsUnitVec ψ := by simp [IsUnitVec, dotProduct, ψ]
      exact ⟨_, proj ψ, ⟨Eq6Proof.proj_posSemidef ψ, by rw [Eq6Proof.trace_proj, hψ]⟩, rfl⟩
    · rintro x ⟨ρ, hρ, rfl⟩
      have hKc := Eq6Proof.isChannel_tensorPow K hχ
      have hEρ : IsDensity (tensorPow K χ ρ) :=
        ⟨Eq6Proof.isChannel_posSemidef hKc hρ.1, by rw [Eq6Proof.isChannel_trace hKc, hρ.2]⟩
      have hSe_dens : IsDensity (idTensor (Fin K → a) (tensorPow K χ) (purificationProj ρ)) :=
        ⟨Eq6Proof.isChannel_posSemidef (Eq6Proof.isChannel_idTensor hKc)
          (Eq6Proof.isDensity_purificationProj hρ).1,
         by rw [Eq6Proof.isChannel_trace (Eq6Proof.isChannel_idTensor hKc),
           (Eq6Proof.isDensity_purificationProj hρ).2]⟩
      unfold coherentInfo entropyExchange BNSNoisyChannel.normalize
      rw [hEρ.2, hSe_dens.2, inv_one, one_smul, one_smul]
      have hle := Eq6Proof.entropy_le_logb_card hEρ
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hle
      linarith [Eq6Proof.entropy_nonneg hSe_dens]
  obtain ⟨L, hL_tend, hL_ge⟩ :=
    Eq6Proof.fekete_superadditive hcap_nn (Eq6Proof.capUnitaryN_superadditive hχ) hcap_div_bdd
  refine ⟨L, hL_tend, hQE_ne, hQE_bdd, ?_⟩
  rw [hQE_eq]
  refine csSup_le hNoEnc_ne ?_
  intro q hq
  -- Show `q ≤ L` by showing `q ≤ L + δ` for all `δ > 0`
  by_contra hlt
  push Not at hlt
  set δ : ℝ := q - L
  have hδ : 0 < δ := sub_pos.mpr hlt
  -- Pick k ≥ 1 with 3 / k < δ / 2
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (6 / δ)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this; simp at hk_gt; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hδ]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h3k : 3 / (k : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have : 6 < δ * k := by rwa [div_lt_iff₀ hδ, mul_comm] at hk_gt
    linarith
  -- Pick η > 0 with η < 1/72 and (2 * √(2 * η) + 2 * η) * log₂ |a| < δ / 2
  set C : ℝ := Real.logb 2 (Fintype.card a) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ Real.logb 2 (Fintype.card a) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
    linarith
  set η : ℝ := min (1 / 100) ((δ / (12 * C)) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hη_lt : η < 1 / 72 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_le1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hη_err : (2 * Real.sqrt (2 * η) + 2 * η) * Real.logb 2 (Fintype.card a) < δ / 2 := by
    have hη_sq : η ≤ (δ / (12 * C)) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt (2 * η) ≤ 2 * (δ / (12 * C)) := by
      have h1 : 2 * η ≤ (2 * (δ / (12 * C))) ^ 2 := by nlinarith
      calc Real.sqrt (2 * η) ≤ Real.sqrt ((2 * (δ / (12 * C))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * (δ / (12 * C)) := Real.sqrt_sq (by positivity)
    have h2η_le : η ≤ δ / (12 * C) := by
      have hle : Real.sqrt η ≤ δ / (12 * C) := by
        calc Real.sqrt η ≤ Real.sqrt ((δ / (12 * C)) ^ 2) := Real.sqrt_le_sqrt hη_sq
          _ = δ / (12 * C) := Real.sqrt_sq (by positivity)
      have hsq : η ≤ Real.sqrt η := by
        have h1 : Real.sqrt η ≤ 1 := by
          calc Real.sqrt η ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hη_le1
            _ = 1 := Real.sqrt_one
        nlinarith [Real.mul_self_sqrt (le_of_lt hη_pos), Real.sqrt_nonneg η]
      linarith
    have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card a) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
    have hlog_lt : Real.logb 2 (Fintype.card a) < C := by linarith
    have hsum_le : 2 * Real.sqrt (2 * η) + 2 * η ≤ 6 * (δ / (12 * C)) := by linarith
    calc (2 * Real.sqrt (2 * η) + 2 * η) * Real.logb 2 (Fintype.card a)
        ≤ 6 * (δ / (12 * C)) * Real.logb 2 (Fintype.card a) :=
          mul_le_mul_of_nonneg_right hsum_le hlog_nn
      _ < 6 * (δ / (12 * C)) * C :=
          mul_lt_mul_of_pos_left hlog_lt (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt hC_pos]; ring
  -- Apply `hq` with ε₁ = η / k
  set ε₁ : ℝ := η / (k : ℝ)
  have hε₁_pos : 0 < ε₁ := div_pos hη_pos hk_pos
  have hε₁_le1 : ε₁ ≤ 1 := by
    rw [div_le_one hk_pos]
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  obtain ⟨N, hN1, ρ, D, hρ, hD, hq_eq, hfid⟩ := hq ε₁ hε₁_pos
  obtain ⟨ρk, Dk, hρk, hDk, hρk_ent, hfid_k⟩ := Eq6Proof.tensor_amplify_noEnc χ hχ N k ρ hρ D hD
  have hkN1 : 1 ≤ k * N := Nat.mul_pos (by omega) (by omega)
  have hkN_pos : (0 : ℝ) < ((k * N : ℕ) : ℝ) := Nat.cast_pos.mpr hkN1
  have hfid_ge : 1 - η ≤ entFidelity ρk (Dk ∘ tensorPow (k * N) χ) := by
    rw [hfid_k]
    have h1 : (1 - ε₁) ^ k ≤ (entFidelity ρ (D ∘ tensorPow N χ)) ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hε₁_le1) (le_of_lt hfid) k
    have h2 := Eq6Proof.bernoulli_pow (k := k) hε₁_le1
    have hke : (k : ℝ) * ε₁ = η := mul_div_cancel₀ η (ne_of_gt hk_pos)
    rw [hke] at h2
    linarith
  -- Apply lemma_2 to φ = purification ρk and σ = idTensor _ (Dk ∘ tensorPow (k*N) χ) (purificationProj ρk)
  let Φ : Op (Fin (k * N) → a) (Fin (k * N) → a) := Dk ∘ tensorPow (k * N) χ
  have hΦ : IsChannel Φ := by
    obtain ⟨mD, KD, hKD_eq, hKD_tp⟩ := hDk
    obtain ⟨mC, KC, hKC_eq, hKC_tp⟩ := Eq6Proof.isChannel_tensorPow (k * N) hχ
    refine ⟨mD * mC, fun idx => KD (finProdFinEquiv.symm idx).1 * KC (finProdFinEquiv.symm idx).2,
      fun X => ?_, ?_⟩
    · simp only [Φ, Function.comp_apply, hKD_eq, hKC_eq]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, (KC j)ᴴ * (KD i)ᴴ * (KD i * KC j)
          = ∑ j, (KC j)ᴴ * (∑ i, (KD i)ᴴ * KD i) * KC j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]
        _ = 1 := by simp_rw [hKD_tp, Matrix.mul_one]; exact hKC_tp
  let φ := purification ρk
  have hφ_unit : IsUnitVec φ := by
    unfold IsUnitVec; rw [← Eq6Proof.trace_proj φ]
    exact (Eq6Proof.isDensity_purificationProj hρk).2
  let σ := idTensor (Fin (k * N) → a) Φ (purificationProj ρk)
  have hσ_dens : IsDensity σ :=
    ⟨Eq6Proof.isChannel_posSemidef (Eq6Proof.isChannel_idTensor hΦ)
      (Eq6Proof.isDensity_purificationProj hρk).1,
     by rw [Eq6Proof.isChannel_trace (Eq6Proof.isChannel_idTensor hΦ),
       (Eq6Proof.isDensity_purificationProj hρk).2]⟩
  have hexp_ge : 1 - η ≤ expect φ σ := by
    rw [← Eq6Proof.entFidelity_eq_expect_purification hρk hΦ]; exact hfid_ge
  have hlem2 := (QCapNoEncoding.lemma_2 φ hφ_unit σ hσ_dens η hexp_ge hη_lt).1
  have hL_φ : ptraceLeft (proj φ) = ρk := Eq6Proof.ptraceLeft_purificationProj hρk
  have hL_σ : ptraceLeft σ = Φ ρk := by
    rw [Eq6Proof.ptraceLeft_idTensor hΦ, Eq6Proof.ptraceLeft_purificationProj hρk]
  rw [hL_φ, hL_σ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hlem2
  have hS_diff : entropy ρk - entropy (Φ ρk) ≤
      2 * Real.sqrt (2 * η) * ((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a) + 2 := by
    have := (abs_le.mp hlem2).2
    linarith
  -- Quantum Fano inequality
  have hfano := Eq6Proof.quantum_fano_weak hρk hΦ
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at hfano
  have h1mF : 1 - entFidelity ρk Φ ≤ η := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card a) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  have hfano' : entropyExchange ρk Φ ≤
      1 + 2 * η * (((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a)) := by
    have hmul : 2 * (1 - entFidelity ρk Φ) * (((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a)) ≤
        2 * η * (((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Data processing inequality for coherent information
  have hdpi := Eq6Proof.coherentInfo_data_processing hρk (Eq6Proof.isChannel_tensorPow (k * N) hχ) hDk
  have hci_Φ : coherentInfo ρk Φ = entropy (Φ ρk) - entropyExchange ρk Φ := by
    unfold coherentInfo BNSNoisyChannel.normalize
    rw [Eq6Proof.isChannel_trace hΦ, hρk.2, inv_one, one_smul]
  have hci_le_cap : coherentInfo ρk (tensorPow (k * N) χ) ≤ capUnitaryN χ (k * N) :=
    le_csSup (hcap_bdd (k * N)) ⟨ρk, hρk, rfl⟩
  -- Combine all inequalities and divide by k * N
  have htot : entropy ρk ≤ capUnitaryN χ (k * N) +
      (2 * Real.sqrt (2 * η) + 2 * η) * ((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a) + 3 := by
    linarith
  have hq_kN : entropy ρk / ((k * N : ℕ) : ℝ) = q := by
    rw [hρk_ent, Nat.cast_mul, ← hq_eq]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [ne_of_gt hk_pos, hN0]
  have hdiv := div_le_div_of_nonneg_right htot (le_of_lt hkN_pos)
  rw [hq_kN] at hdiv
  have hsplit : (capUnitaryN χ (k * N) +
      (2 * Real.sqrt (2 * η) + 2 * η) * ((k * N : ℕ) : ℝ) * Real.logb 2 (Fintype.card a) + 3) /
      ((k * N : ℕ) : ℝ) =
      capUnitaryN χ (k * N) / ((k * N : ℕ) : ℝ) +
      (2 * Real.sqrt (2 * η) + 2 * η) * Real.logb 2 (Fintype.card a) +
      3 / ((k * N : ℕ) : ℝ) := by
    field_simp [ne_of_gt hkN_pos]
  rw [hsplit] at hdiv
  have h3kN : 3 / ((k * N : ℕ) : ℝ) ≤ 3 / (k : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) hk_pos ?_
    have : k ≤ k * N := Nat.le_mul_of_pos_right k (by omega)
    exact_mod_cast this
  have hcap_le_L := hL_ge (k * N) hkN1
  linarith
