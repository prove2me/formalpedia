-- Prove2me | solution 1 for PlanckThermal.eq_C10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:05:00.68624+00:00
-- url     : https://prove2.me/submissions/60332b26-838f-422b-af2e-edb511e0d7ff

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace A5Bures

open WildeQIT WildeQIT.Gentle

lemma cs {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable {a : Type} [Fintype a] [DecidableEq a]

lemma sqrt_conjTranspose (A : Matrix a a ℂ) : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  change star (CFC.sqrt A) = CFC.sqrt A
  exact (CFC.sqrt_nonneg A).star_eq

lemma traceNorm_nonneg' {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : 0 ≤ WildeQIT.traceNorm M := by
  unfold WildeQIT.traceNorm
  have h : (CFC.sqrt (Mᴴ * M)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- canonical purification on the reference system `a` -/
noncomputable def pur (ρ : Matrix a a ℂ) : a × a → ℂ := fun p => CFC.sqrt ρ p.2 p.1

/-- reshape of a vector on `r × a` into an `a × r` matrix -/
def resh {r : Type} (ψ : r × a → ℂ) : Matrix a r ℂ := fun i j => ψ (j, i)

lemma isPurification_iff {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ) :
    IsPurification ψ ρ ↔ resh ψ * (resh ψ)ᴴ = ρ := by
  unfold IsPurification
  constructor
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  · intro h
    rw [← h]
    ext i j
    simp [resh, partialTraceLeft, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]

lemma pur_isPurification (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) : IsPurification (pur ρ) ρ := by
  rw [isPurification_iff]
  have h1 : resh (pur ρ) = CFC.sqrt ρ := by
    ext i j; rfl
  rw [h1, sqrt_conjTranspose, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

lemma resh_kron {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (U : Matrix r r ℂ) :
    resh ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) = resh ψ * Uᵀ := by
  ext i j
  simp [resh, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_comm]

lemma pur_unitary {r : Type} [Fintype r] [DecidableEq r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (U : Matrix r r ℂ) (hU : U ∈ unitaryGroup r ℂ) :
    IsPurification ((U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  rw [resh_kron, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ]
  have hUT : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h2 : Uᵀ ∈ unitaryGroup r ℂ := Matrix.transpose_mem_unitaryGroup_iff.mpr hU
    exact Matrix.mem_unitaryGroup_iff.mp h2
  rw [hUT, Matrix.one_mul, h]

lemma pur_smul {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) (c : ℂ) (hc : ‖c‖ = 1) : IsPurification (c • ψ) ρ := by
  rw [isPurification_iff] at h ⊢
  have : resh (c • ψ) = c • resh ψ := by ext i j; rfl
  rw [this, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]
  have hc' : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [hc', one_smul]

lemma pur_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = ρ.trace := by
  rw [isPurification_iff] at h
  rw [← h]
  simp [resh, dotProduct, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, mul_comm]
  exact Finset.sum_comm


lemma rf_ge {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ‖star φ ⬝ᵥ ψ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
  have hG := WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ
  have h := hG.2 (show ‖star φ ⬝ᵥ (((1 : Matrix r r ℂ) ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ)‖ ^ 2 ∈ _ from
    ⟨1, one_mem _, rfl⟩)
  rw [one_kronecker_one, one_mulVec] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (traceNorm_nonneg' _) two_ne_zero).mp h

lemma rf_attained {r : Type} [Fintype r] [DecidableEq r] (ρ σ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (φ ψ : r × a → ℂ) (hφ : IsPurification φ ρ) (hψ : IsPurification ψ σ) :
    ∃ ψ' : r × a → ℂ, IsPurification ψ' σ ∧
      star φ ⬝ᵥ ψ' = ((traceNorm (CFC.sqrt ρ * CFC.sqrt σ) : ℝ) : ℂ) := by
  obtain ⟨U, hU, hx⟩ := (WildeQIT.Gentle.theorem_9_2_1 ρ σ hρ hσ φ ψ hφ hψ).1
  set ψ0 := (U ⊗ₖ (1 : Matrix a a ℂ)) *ᵥ ψ with hψ0def
  have hψ0 : IsPurification ψ0 σ := pur_unitary ψ σ hψ U hU
  have hn : ‖star φ ⬝ᵥ ψ0‖ = traceNorm (CFC.sqrt ρ * CFC.sqrt σ) := by
    have := (pow_left_inj₀ (traceNorm_nonneg' _) (norm_nonneg _) two_ne_zero).mp hx
    exact this.symm
  set w := star φ ⬝ᵥ ψ0 with hwdef
  by_cases hw : w = 0
  · refine ⟨ψ0, hψ0, ?_⟩
    rw [← hn, ← hwdef, hw]; simp
  · have hwn : (‖w‖ : ℂ) ≠ 0 := by
      simpa using hw
    refine ⟨(star w / (‖w‖ : ℂ)) • ψ0, pur_smul _ _ hψ0 _ ?_, ?_⟩
    · rw [norm_div, norm_star]; simp [hw]
    · rw [dotProduct_smul, smul_eq_mul, ← hwdef, ← hn]
      rw [div_mul_eq_mul_div, mul_comm (star w) w, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast; ring

lemma dens_norm {r : Type} [Fintype r] (ψ : r × a → ℂ) (ρ : Matrix a a ℂ)
    (hρ : IsDensityOperator ρ) (h : IsPurification ψ ρ) : star ψ ⬝ᵥ ψ = 1 := by
  rw [pur_norm ψ ρ h, hρ.2]

lemma rf_le_one (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ 1 := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have hc := cs (pur ρ) ψ'
  rw [he, dens_norm _ _ hρ (pur_isPurification ρ hρ.1), dens_norm _ _ hσ hψ'] at hc
  simp only [Complex.one_re, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hc
  nlinarith [traceNorm_nonneg' (CFC.sqrt ρ * CFC.sqrt σ)]

lemma rf_le_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ≤ traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) (pur_isPurification ρ hρ.1)
    (pur_isPurification σ hσ.1)
  have h := rf_ge σ ρ hσ hρ ψ' (pur ρ) hψ' (pur_isPurification ρ hρ.1)
  rw [Matrix.star_dotProduct, norm_star, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (traceNorm_nonneg' _)] at h
  exact h

lemma rf_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) :=
  le_antisymm (rf_le_symm ρ σ hρ hσ) (rf_le_symm σ ρ hσ hρ)


lemma key_ineq {ι : Type} [Fintype ι] (x y z : ι → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (hz : star z ⬝ᵥ z = 1) :
    ‖star x ⬝ᵥ y‖ * ‖star y ⬝ᵥ z‖ -
      Real.sqrt (1 - ‖star x ⬝ᵥ y‖ ^ 2) * Real.sqrt (1 - ‖star y ⬝ᵥ z‖ ^ 2) ≤ ‖star x ⬝ᵥ z‖ := by
  set c := star y ⬝ᵥ x with hc
  set e := star y ⬝ᵥ z with he
  have hcx : star x ⬝ᵥ y = star c := by rw [hc, Matrix.star_dotProduct]
  have hzy : star z ⬝ᵥ y = star e := by rw [he, Matrix.star_dotProduct]
  set x' := x - c • y with hx'
  set z' := z - e • y with hz'
  have h1 : star x' ⬝ᵥ z' = star x ⬝ᵥ z - star c * e := by
    simp only [hx', hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, ← he, hcx]
    ring
  have h2 : star x' ⬝ᵥ x' = 1 - star c * c := by
    simp only [hx', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hx, ← hc, hcx]
    ring
  have h3 : star z' ⬝ᵥ z' = 1 - star e * e := by
    simp only [hz', star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hy, hz, ← he, hzy]
    ring
  have hnc : ‖star x ⬝ᵥ y‖ = ‖c‖ := by rw [hcx, norm_star]
  have hsc : (star c * c).re = ‖c‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hse : (star e * e).re = ‖e‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hcs := cs x' z'
  rw [h1, h2, h3] at hcs
  simp only [Complex.sub_re, Complex.one_re, hsc, hse] at hcs
  rw [hnc]
  -- ‖⟨x,z⟩ - star c e‖ ≤ sqrt((1-‖c‖²)(1-‖e‖²))
  have he1 : ‖e‖ ^ 2 ≤ 1 := by
    have := cs y z
    rw [hy, hz] at this
    simpa [← he] using this
  have hb : ‖star x ⬝ᵥ z - star c * e‖ ≤ Real.sqrt (1 - ‖c‖ ^ 2) * Real.sqrt (1 - ‖e‖ ^ 2) := by
    rw [← Real.sqrt_mul' _ (by linarith : (0:ℝ) ≤ 1 - ‖e‖ ^ 2)]
    exact Real.le_sqrt_of_sq_le hcs
  have htri : ‖star c * e‖ ≤ ‖star x ⬝ᵥ z‖ + ‖star x ⬝ᵥ z - star c * e‖ := by
    have := norm_sub_le (star x ⬝ᵥ z) (star x ⬝ᵥ z - star c * e)
    simpa using this
  rw [norm_mul, norm_star] at htri
  linarith

lemma arccos_tri (p q s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs : p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) ≤ s) :
    Real.arccos s ≤ Real.arccos p + Real.arccos q := by
  have hα := Real.arccos_le_pi_div_two.mpr hp0
  have hβ := Real.arccos_le_pi_div_two.mpr hq0
  have hcos : Real.cos (Real.arccos p + Real.arccos q) =
      p * q - Real.sqrt (1 - p ^ 2) * Real.sqrt (1 - q ^ 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hp1, Real.cos_arccos (by linarith) hq1,
      Real.sin_arccos, Real.sin_arccos]
  calc Real.arccos s ≤ Real.arccos (Real.cos (Real.arccos p + Real.arccos q)) :=
        Real.arccos_le_arccos (by rw [hcos]; exact hs)
    _ = Real.arccos p + Real.arccos q :=
        Real.arccos_cos (add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)) (by linarith)

lemma buresAngle_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresAngle ρ σ = Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt σ)) := by
  unfold PlanckThermal.buresAngle WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]

lemma buresAngle_symm (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) : PlanckThermal.buresAngle ρ σ = PlanckThermal.buresAngle σ ρ := by
  rw [buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]

lemma buresAngle_triangle (ρ σ κ : Matrix a a ℂ) (hρ : IsDensityOperator ρ)
    (hσ : IsDensityOperator σ) (hκ : IsDensityOperator κ) :
    PlanckThermal.buresAngle ρ κ ≤ PlanckThermal.buresAngle ρ σ + PlanckThermal.buresAngle σ κ := by
  have pσ := pur_isPurification σ hσ.1
  obtain ⟨ψρ, hψρ, hρe⟩ := rf_attained σ ρ hσ hρ (pur σ) (pur ρ) pσ (pur_isPurification ρ hρ.1)
  obtain ⟨ψκ, hψκ, hκe⟩ := rf_attained σ κ hσ hκ (pur σ) (pur κ) pσ (pur_isPurification κ hκ.1)
  have key := key_ineq ψρ (pur σ) ψκ (dens_norm _ _ hρ hψρ) (dens_norm _ _ hσ pσ)
    (dens_norm _ _ hκ hψκ)
  have h1 : ‖star ψρ ⬝ᵥ pur σ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt ρ) := by
    rw [Matrix.star_dotProduct, norm_star, hρe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (traceNorm_nonneg' _)]
  have h2 : ‖star (pur σ) ⬝ᵥ ψκ‖ = traceNorm (CFC.sqrt σ * CFC.sqrt κ) := by
    rw [hκe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (traceNorm_nonneg' _)]
  have h3 : ‖star ψρ ⬝ᵥ ψκ‖ ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt κ) :=
    rf_ge ρ κ hρ hκ ψρ ψκ hψρ hψκ
  rw [h1, h2] at key
  have hA := arccos_tri _ _ _ (traceNorm_nonneg' _) (rf_le_one _ _ hσ hρ) (traceNorm_nonneg' _)
    (rf_le_one _ _ hσ hκ) key
  rw [buresAngle_eq, buresAngle_eq, buresAngle_eq, rf_symm ρ σ hρ hσ]
  calc Real.arccos (traceNorm (CFC.sqrt ρ * CFC.sqrt κ))
      ≤ Real.arccos ‖star ψρ ⬝ᵥ ψκ‖ := Real.arccos_le_arccos h3
    _ ≤ _ := hA


lemma rf_self (ρ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) :
    traceNorm (CFC.sqrt ρ * CFC.sqrt ρ) = 1 := by
  rw [CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
  unfold WildeQIT.traceNorm
  have hH : ρᴴ = ρ := hρ.1.isHermitian.eq
  rw [hH, CFC.sqrt_mul_self ρ hρ.1.nonneg, hρ.2]
  simp

lemma rf_eq_one_imp (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (h : traceNorm (CFC.sqrt ρ * CFC.sqrt σ) = 1) : ρ = σ := by
  have pρ := pur_isPurification ρ hρ.1
  obtain ⟨ψ', hψ', he⟩ := rf_attained ρ σ hρ hσ (pur ρ) (pur σ) pρ (pur_isPurification σ hσ.1)
  rw [h] at he
  have n1 := dens_norm _ _ hρ pρ
  have n2 := dens_norm _ _ hσ hψ'
  have he' : star ψ' ⬝ᵥ pur ρ = 1 := by
    rw [show star ψ' ⬝ᵥ pur ρ = star (star (pur ρ) ⬝ᵥ ψ') by
      rw [Matrix.star_dotProduct], he]
    simp
  have hz : star (pur ρ - ψ') ⬝ᵥ (pur ρ - ψ') = 0 := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, n1, n2, he, he']
    simp only [Complex.ofReal_one]
    ring
  have heq : pur ρ = ψ' := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)
  rw [isPurification_iff] at pρ hψ'
  rw [← pρ, ← hψ', heq]

lemma rf_eq_one_iff (ρ σ : Matrix a a ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    1 ≤ traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ↔ ρ = σ := by
  constructor
  · intro h
    exact rf_eq_one_imp ρ σ hρ hσ (le_antisymm (rf_le_one ρ σ hρ hσ) h)
  · rintro rfl
    rw [rf_self ρ hρ]

lemma buresDist_eq (ρ σ : Matrix a a ℂ) :
    PlanckThermal.buresDist ρ σ = Real.sqrt (2 * (1 - traceNorm (CFC.sqrt ρ * CFC.sqrt σ))) := by
  unfold PlanckThermal.buresDist WildeQIT.fidelity WildeQIT.rootFidelity
  rw [Real.sqrt_sq (traceNorm_nonneg' _)]


lemma sin_mul_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    x * Real.sin y ≤ y * Real.sin x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_refl 0, Real.pi_pos.le⟩)
    (show y ∈ Set.Icc 0 Real.pi from ⟨hy0.le, hy⟩)
    (show (0 : ℝ) ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy)
    (show (0 : ℝ) ≤ x / y by positivity) (show 1 - x / y + x / y = 1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ x hy0.ne'] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hy0] at h
  linarith

lemma convexOn_arccos_sq : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.arccos x ^ 2) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
  · exact (Real.continuous_arccos.pow 2).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact ((Real.hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (fun x => Real.arccos x ^ 2) x =
        -(2 * Real.arccos x / Real.sqrt (1 - x ^ 2)) := by
      intro x hx
      have := (Real.hasDerivAt_arccos (x := x) (by linarith [hx.1]) (by linarith [hx.2])).pow 2
      rw [show (fun x => Real.arccos x ^ 2) = Real.arccos ^ 2 from rfl, this.deriv]
      field_simp
      ring
    intro x hx y hy hxy
    rw [hd x hx, hd y hy, neg_le_neg_iff, ← Real.sin_arccos, ← Real.sin_arccos]
    have hAB : Real.arccos y ≤ Real.arccos x := Real.arccos_le_arccos hxy
    have hA0 : 0 < Real.arccos y := Real.arccos_pos.mpr hy.2
    have hB0 : 0 < Real.arccos x := Real.arccos_pos.mpr hx.2
    have hBpi : Real.arccos x ≤ Real.pi := Real.arccos_le_pi x
    have hApi2 : Real.arccos y ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hy.1.le
    have hBpi2 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx.1.le
    have hsA : 0 < Real.sin (Real.arccos y) :=
      Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos])
    have hsB : 0 < Real.sin (Real.arccos x) :=
      Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith [Real.pi_pos])
    rw [div_le_div_iff₀ hsA hsB]
    have := sin_mul_le _ _ hA0 hAB hBpi
    linarith

/-- Two purifications glued on the reference system `Bool × a` with weights `√s`, `√t`. -/
noncomputable def glue (s t : ℝ) (φ₁ φ₂ : a × a → ℂ) : (Bool × a) × a → ℂ :=
  fun p => if p.1.1 then ((Real.sqrt s : ℝ) : ℂ) * φ₁ (p.1.2, p.2)
    else ((Real.sqrt t : ℝ) : ℂ) * φ₂ (p.1.2, p.2)

lemma glue_pur (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ : a × a → ℂ) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsPurification φ₁ ρ₁) (h₂ : IsPurification φ₂ ρ₂) :
    IsPurification (glue s t φ₁ φ₂) ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  rw [isPurification_iff] at h₁ h₂ ⊢
  rw [← h₁, ← h₂]
  have hs' : ((Real.sqrt s : ℝ) : ℂ) * star ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : ((Real.sqrt t : ℝ) : ℂ) * star ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  ext i j
  simp only [resh, glue, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, star_mul']
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← ht']
    ring

lemma glue_inner (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (φ₁ φ₂ ψ₁ ψ₂ : a × a → ℂ) :
    star (glue s t φ₁ φ₂) ⬝ᵥ glue s t ψ₁ ψ₂ =
      (s : ℂ) * (star φ₁ ⬝ᵥ ψ₁) + (t : ℂ) * (star φ₂ ⬝ᵥ ψ₂) := by
  have hs' : star ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs]
  have ht' : star ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  simp only [dotProduct, glue, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
    Bool.false_eq_true, if_false, star_mul', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hs']
    ring
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← ht']
    ring

lemma mix_density (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ρ₁ ρ₂ : Matrix a a ℂ)
    (h₁ : IsDensityOperator ρ₁) (h₂ : IsDensityOperator ρ₂) :
    IsDensityOperator ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) := by
  refine ⟨(h₁.1.smul (by exact_mod_cast hs)).add (h₂.1.smul (by exact_mod_cast ht)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h₁.2, h₂.2, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hst, Complex.ofReal_one]

lemma rf_concave (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (ρ₁ ρ₂ σ₁ σ₂ : Matrix a a ℂ) (dρ₁ : IsDensityOperator ρ₁) (dρ₂ : IsDensityOperator ρ₂)
    (dσ₁ : IsDensityOperator σ₁) (dσ₂ : IsDensityOperator σ₂) :
    s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂) ≤
      traceNorm (CFC.sqrt ((s : ℂ) • ρ₁ + (t : ℂ) • ρ₂) *
        CFC.sqrt ((s : ℂ) • σ₁ + (t : ℂ) • σ₂)) := by
  have p₁ := pur_isPurification ρ₁ dρ₁.1
  have p₂ := pur_isPurification ρ₂ dρ₂.1
  obtain ⟨ψ₁, hψ₁, he₁⟩ := rf_attained ρ₁ σ₁ dρ₁ dσ₁ (pur ρ₁) (pur σ₁) p₁
    (pur_isPurification σ₁ dσ₁.1)
  obtain ⟨ψ₂, hψ₂, he₂⟩ := rf_attained ρ₂ σ₂ dρ₂ dσ₂ (pur ρ₂) (pur σ₂) p₂
    (pur_isPurification σ₂ dσ₂.1)
  have hP := glue_pur s t hs ht (pur ρ₁) (pur ρ₂) ρ₁ ρ₂ p₁ p₂
  have hQ := glue_pur s t hs ht ψ₁ ψ₂ σ₁ σ₂ hψ₁ hψ₂
  have hg := rf_ge _ _ (mix_density s t hs ht hst ρ₁ ρ₂ dρ₁ dρ₂)
    (mix_density s t hs ht hst σ₁ σ₂ dσ₁ dσ₂) _ _ hP hQ
  rw [glue_inner s t hs ht, he₁, he₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hg
  calc s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)
      ≤ |s * traceNorm (CFC.sqrt ρ₁ * CFC.sqrt σ₁) + t * traceNorm (CFC.sqrt ρ₂ * CFC.sqrt σ₂)| :=
        le_abs_self _
    _ ≤ _ := hg

end A5Bures

open PlanckThermal

namespace ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `U diag(f) U†`. -/
noncomputable def cd (U : Matrix d d ℂ) (f : d → ℂ) : Matrix d d ℂ := U * diagonal f * Uᴴ

lemma unitary_mul_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma conj_mul_unitary {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma cd_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f g : d → ℂ) :
    cd U f * cd U g = cd U (fun i => f i * g i) := by
  unfold cd
  calc U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f i * g i) * Uᴴ := by
        rw [conj_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f),
          diagonal_mul_diagonal]

lemma cd_add (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f + cd U g = cd U (fun i => f i + g i) := by
  unfold cd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cd_sub (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f - cd U g = cd U (fun i => f i - g i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma cd_smul (U : Matrix d d ℂ) (c : ℂ) (f : d → ℂ) :
    c • cd U f = cd U (fun i => c * f i) := by
  unfold cd
  have h : diagonal (fun i => c * f i) = c • diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma cd_neg (U : Matrix d d ℂ) (f : d → ℂ) : -cd U f = cd U (fun i => -f i) := by
  unfold cd
  have h : diagonal (fun i => -f i) = -diagonal f := by
    rw [← diagonal_neg]
  rw [h, Matrix.mul_neg, Matrix.neg_mul]

lemma cd_conjTranspose (U : Matrix d d ℂ) (f : d → ℂ) :
    (cd U f)ᴴ = cd U (fun i => star (f i)) := by
  unfold cd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma cd_trace {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    (cd U f).trace = ∑ i, f i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, trace_diagonal]

lemma cd_exp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    NormedSpace.exp (cd U f) = cd U (fun i => Complex.exp (f i)) := by
  unfold cd
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (unitary_mul_conj hU)
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conj hU, conj_mul_unitary hU⟩, rfl⟩
  rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [Complex.exp_eq_exp_ℂ]

lemma gibbs_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (β : ℝ) (g : d → ℝ) :
    gibbs β (cd U (fun i => (g i : ℂ))) =
      cd U (fun i => ((Real.exp (-β * g i) / ∑ j, Real.exp (-β * g j) : ℝ) : ℂ)) := by
  unfold gibbs
  have h1 : -((β : ℂ) • cd U (fun i => (g i : ℂ))) = cd U (fun i => ((-β * g i : ℝ) : ℂ)) := by
    rw [cd_smul, cd_neg]
    congr 1
    ext i
    push_cast
    ring
  rw [h1, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  push_cast
  rw [div_eq_inv_mul]

lemma cd_nonneg (U : Matrix d d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ cd U (fun i => (g i : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  unfold cd
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hg i

lemma cd_sqrt {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    CFC.sqrt (cd U (fun i => (g i : ℂ))) = cd U (fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [cd_mul hU]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]
  · exact cd_nonneg U _ (fun i => Real.sqrt_nonneg _)

lemma traceNorm_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    WildeQIT.traceNorm (cd U (fun i => (g i : ℂ))) = ∑ i, g i := by
  unfold WildeQIT.traceNorm
  rw [cd_conjTranspose, cd_mul hU]
  have h : (fun i => star ((g i : ℂ)) * (g i : ℂ)) = fun i => ((g i * g i : ℝ) : ℂ) := by
    ext i
    simp
  rw [h, cd_sqrt hU _ (fun i => mul_self_nonneg _), cd_trace hU]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.sqrt_mul_self (hg i)]

lemma cd_isHermitian (U : Matrix d d ℂ) (g : d → ℝ) : (cd U (fun i => (g i : ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [cd_conjTranspose]
  congr 1
  ext i
  simp

lemma rayleigh_cd (U : Matrix d d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star v ⬝ᵥ (cd U (fun i => (g i : ℂ)) *ᵥ v)).re = ∑ i, g i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma cd_one (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) :
    cd U (fun _ => ((1 : ℝ) : ℂ)) = 1 := by
  unfold cd
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : d => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, unitary_mul_conj hU]

lemma unit_sum (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = 1 := by
  have h := rayleigh_cd U (fun _ => 1) v
  rw [cd_one U hU, Matrix.one_mulVec, hv] at h
  simpa using h.symm

/-- The `i`-th column of `U`. -/
lemma col_props (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 ∧
      Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  refine ⟨?_, h2⟩
  rw [Matrix.dotProduct_mulVec]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [h]
  simp [dotProduct, Pi.single_apply]

lemma rayleigh_col (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (i : d) :
    g i ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
  obtain ⟨h1, h2⟩ := col_props U hU i
  refine ⟨U *ᵥ Pi.single i 1, h1, ?_⟩
  rw [rayleigh_cd, h2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma seminorm_ind (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (c : ℝ) :
    specSeminorm (cd U (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ))) = |c| := by
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = fun i => if i ∈ I₁ then c else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ)) = fun i => (g i : ℂ) by rw [hg]]
  have hval : ∀ r ∈ rayleighSet (cd U (fun i => (g i : ℂ))),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = c * t := by
    rintro r ⟨v, hv, rfl⟩
    refine ⟨∑ i, (if i ∈ I₁ then 1 else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    · calc ∑ i, (if i ∈ I₁ then (1 : ℝ) else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
            ≤ ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ I₁
              · rw [if_pos hi, one_mul]
              · rw [if_neg hi, zero_mul]; positivity
        _ = 1 := unit_sum U hU v hv
    · rw [rayleigh_cd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg]
      beta_reduce
      split_ifs <;> ring
  obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨i₀, hi₀⟩ := hI₀
  have hm1 : c ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₁
    simpa [hg, hi₁] using this
  have hm0 : (0 : ℝ) ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₀
    have hi₀' : i₀ ∉ I₁ := Finset.mem_compl.mp hi₀
    simpa [hg, hi₀'] using this
  unfold specSeminorm lamMax lamMin
  rcases le_total 0 c with hc | hc
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      positivity
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonneg hc, sub_zero]
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonpos hc, zero_sub]


lemma cd_apply (U : Matrix d d ℂ) (f : d → ℂ) (i j : d) :
    cd U f i j = ∑ k, U i k * f k * star (U j k) := by
  unfold cd
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cd_const {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (c : ℂ) :
    cd U (fun _ => c) = c • (1 : Matrix d d ℂ) := by
  unfold cd
  rw [show (diagonal fun _ : d => c) = c • (1 : Matrix d d ℂ) by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, h]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_conj hU]

lemma cd_pow {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) (n : ℕ) :
    cd U f ^ n = cd U (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [cd_const hU, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, cd_mul hU]
    simp only [← pow_succ]

lemma aeval_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (cd U (fun i => (p i : ℂ))) q = cd U (fun i => ((q.eval (p i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    rw [cd_const hU]
    rw [show (a • (1 : Matrix d d ℂ)) = ((a : ℂ) • (1 : Matrix d d ℂ)) from by
      rw [← Complex.coe_smul]]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, cd_add]
    congr 1
    ext i
    simp
  | monomial n a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, cd_pow hU,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      show (a • cd U fun i => (p i : ℂ) ^ (n + 1)) = ((a : ℂ) • cd U fun i => (p i : ℂ) ^ (n + 1))
        from by rw [← Complex.coe_smul], cd_smul]
    congr 1
    ext i
    simp

lemma spectrum_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) :
    spectrum ℝ (cd U (fun i => (p i : ℂ))) ⊆ Set.range p := by
  intro x hx
  have hx' : (algebraMap ℝ ℂ x) ∈ spectrum ℂ (cd U (fun i => (p i : ℂ))) :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hx
  have hconj : spectrum ℂ (cd U (fun i => (p i : ℂ))) =
      spectrum ℂ (diagonal (fun i => (p i : ℂ))) := by
    unfold cd
    have := Unitary.spectrum_star_right_conjugate (R := ℂ)
      (a := diagonal (fun i => (p i : ℂ))) (U := ⟨U, hU⟩)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hconj, spectrum_diagonal] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨i, ?_⟩
  have : ((p i : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by simpa using hi
  exact_mod_cast this

lemma cfc_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (f : ℝ → ℝ) :
    cfc f (cd U (fun i => (p i : ℂ))) = cd U (fun i => ((f (p i) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (cd U (fun i => (p i : ℂ))) := cd_isHermitian U p
  let S : Finset ℝ := Finset.univ.image p
  let q : Polynomial ℝ := Lagrange.interpolate S id f
  have hq : ∀ x ∈ S, q.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) hx
  have hcong : (spectrum ℝ (cd U (fun i => (p i : ℂ)))).EqOn f q.eval := by
    intro x hx
    obtain ⟨i, rfl⟩ := spectrum_cd hU p hx
    exact (hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).symm
  rw [cfc_congr hcong, cfc_polynomial q _ hA, aeval_cd hU]
  congr 1
  ext i
  rw [hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]

lemma cd_posDef {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i) :
    (cd U (fun i => (p i : ℂ))).PosDef := by
  unfold cd
  have h := Matrix.PosDef.conjTranspose_mul_mul_same (B := Uᴴ)
    (A := diagonal (fun i => (p i : ℂ)))
    (Matrix.posDef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i))
    (by
      intro x y hxy
      have := congrArg (fun v => U *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, unitary_mul_conj hU] using this)
  simpa [conjTranspose_conjTranspose] using h

lemma cd_quad_col {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (cd U g *ᵥ (U *ᵥ Pi.single i 1)) = g i := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  have hv : cd U g *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (diagonal g *ᵥ Pi.single i 1) := by
    unfold cd
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [hv, Matrix.dotProduct_mulVec, h]
  simp [dotProduct, Pi.single_apply, mulVec_diagonal]


end ChiAux

namespace C10Aux

open ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

lemma herm_spec {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

/-- The spectrum of a positive semidefinite matrix lies in `[0, Re Tr A]`. -/
lemma psd_spectrum {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    spectrum ℝ A ⊆ Set.Icc 0 (Matrix.trace A).re := by
  obtain ⟨W, hW, lam, hspec, hnn⟩ : ∃ W : Matrix d d ℂ, W ∈ unitaryGroup d ℂ ∧ ∃ lam : d → ℝ,
      A = cd W (fun i => ((lam i : ℝ) : ℂ)) ∧ ∀ i, 0 ≤ lam i := by
    refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvectorUnitary.2, hA.1.eigenvalues, ?_,
      hA.eigenvalues_nonneg⟩
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  intro x hx
  rw [hspec] at hx ⊢
  obtain ⟨i, rfl⟩ := spectrum_cd hW _ hx
  constructor
  · exact hnn i
  · rw [cd_trace hW, Complex.re_sum]
    simp only [Complex.ofReal_re]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)

lemma density_spectrum {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    IsSelfAdjoint ρ ∧ spectrum ℝ ρ ⊆ Set.Icc 0 1 := by
  refine ⟨hρ.1.1, ?_⟩
  have := psd_spectrum hρ.1
  rw [hρ.2, Complex.one_re] at this
  exact this

/-- `Re Tr(ρσ) ≤ 1` for density matrices. -/
lemma trace_mul_le_one {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (Matrix.trace (ρ * σ)).re ≤ 1 := by
  obtain ⟨U, hU, p, hp⟩ := herm_spec hρ.1.1
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  set τ := Uᴴ * σ * U with hτ
  have hτpsd : τ.PosSemidef := by
    rw [hτ]
    have := hσ.1.conjTranspose_mul_mul_same U
    simpa using this
  have hτtr : Matrix.trace τ = 1 := by
    rw [hτ, Matrix.trace_mul_cycle, unitary_mul_conj hU, Matrix.one_mul, hσ.2]
  have hpnn : ∀ i, 0 ≤ p i := by
    intro i
    have h1 := hρ.1.dotProduct_mulVec_nonneg (U *ᵥ Pi.single i 1)
    rw [hp, cd_quad_col hU] at h1
    exact_mod_cast (Complex.nonneg_iff.mp h1).1
  have hpsum : ∑ i, p i = 1 := by
    have := hρ.2
    rw [hp, cd_trace hU] at this
    exact_mod_cast this
  have hdiag : ∀ i, 0 ≤ (τ i i).re ∧ (τ i i).re ≤ 1 := by
    intro i
    have h0 : ∀ j, 0 ≤ (τ j j).re := fun j => (Complex.nonneg_iff.mp (hτpsd.diag_nonneg)).1
    refine ⟨h0 i, ?_⟩
    have hs : ∑ j, (τ j j).re = 1 := by
      have := congrArg Complex.re hτtr
      rw [Matrix.trace, Complex.re_sum] at this
      simpa using this
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have htr : Matrix.trace (ρ * σ) = ∑ i, (p i : ℂ) * τ i i := by
    rw [hp]
    unfold cd
    calc Matrix.trace (U * diagonal (fun i => (p i : ℂ)) * Uᴴ * σ)
        = Matrix.trace (diagonal (fun i => (p i : ℂ)) * (Uᴴ * σ * U)) := by
          rw [show U * diagonal (fun i => (p i : ℂ)) * Uᴴ * σ =
            U * (diagonal (fun i => (p i : ℂ)) * (Uᴴ * σ)) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by
          rw [← hτ]
          simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  calc ∑ i, ((p i : ℂ) * τ i i).re = ∑ i, p i * (τ i i).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_ofReal_mul]
    _ ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hdiag i).2 (hpnn i)
    _ = 1 := by simp [hpsum]


section Cont

open scoped Matrix.Norms.L2Operator

lemma sqrt_eq_cfc {a : Matrix d d ℂ} (ha : 0 ≤ a) : CFC.sqrt a = cfc Real.sqrt a := by
  rw [CFC.sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]

lemma contOn_sqrt : ContinuousOn (fun ρ : Matrix d d ℂ => CFC.sqrt ρ) {ρ | IsDensity ρ} := by
  have h := continuousOn_cfc (Matrix d d ℂ) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) Real.sqrt
  refine (h.mono ?_).congr ?_
  · intro ρ hρ; exact density_spectrum hρ
  · intro ρ hρ; exact sqrt_eq_cfc (Matrix.nonneg_iff_posSemidef.mpr hρ.1)

lemma contOn_traceNorm (R : ℝ) : ContinuousOn (fun M : Matrix d d ℂ => WildeQIT.traceNorm M)
    {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
  have h := continuousOn_cfc (Matrix d d ℂ) (isCompact_Icc (a := (0 : ℝ)) (b := R)) Real.sqrt
  have hg : ContinuousOn (fun M : Matrix d d ℂ => cfc Real.sqrt (Mᴴ * M))
      {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
    refine h.comp (by fun_prop) ?_
    intro M hM
    exact ⟨Matrix.isHermitian_conjTranspose_mul_self M, hM⟩
  have heq : Set.EqOn (fun M : Matrix d d ℂ => WildeQIT.traceNorm M)
      (fun M => (Matrix.trace (cfc Real.sqrt (Mᴴ * M))).re)
      {M | spectrum ℝ (Mᴴ * M) ⊆ Set.Icc 0 R} := by
    intro M _
    simp only
    unfold WildeQIT.traceNorm
    rw [sqrt_eq_cfc (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self M))]
  refine ContinuousOn.congr ?_ heq
  exact Complex.continuous_re.comp_continuousOn
    ((continuous_id.matrix_trace).comp_continuousOn hg)

end Cont

lemma rf_spectrum {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    spectrum ℝ ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) ⊆ Set.Icc 0 1 := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt ρ * CFC.sqrt σ)
  refine (psd_spectrum hpsd).trans ?_
  apply Set.Icc_subset_Icc le_rfl
  have hsρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := A5Bures.sqrt_conjTranspose ρ
  have hsσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ := A5Bures.sqrt_conjTranspose σ
  have hρρ : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ.1)
  have hσσ : CFC.sqrt σ * CFC.sqrt σ = σ :=
    CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ.1)
  have htr : Matrix.trace ((CFC.sqrt ρ * CFC.sqrt σ)ᴴ * (CFC.sqrt ρ * CFC.sqrt σ)) =
      Matrix.trace (ρ * σ) := by
    rw [conjTranspose_mul, hsρ, hsσ]
    calc Matrix.trace (CFC.sqrt σ * CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt σ))
        = Matrix.trace (CFC.sqrt σ * (ρ * CFC.sqrt σ)) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ) (CFC.sqrt σ), hρρ]
      _ = Matrix.trace (ρ * CFC.sqrt σ * CFC.sqrt σ) := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (ρ * σ) := by rw [Matrix.mul_assoc, hσσ]
  rw [htr]
  exact trace_mul_le_one hρ hσ

lemma contOn_rf : ContinuousOn
    (fun p : Matrix d d ℂ × Matrix d d ℂ => WildeQIT.traceNorm (CFC.sqrt p.1 * CFC.sqrt p.2))
    ({ρ | IsDensity ρ} ×ˢ {ρ | IsDensity ρ}) := by
  have h1 : ContinuousOn (fun p : Matrix d d ℂ × Matrix d d ℂ => CFC.sqrt p.1 * CFC.sqrt p.2)
      ({ρ | IsDensity ρ} ×ˢ {ρ | IsDensity ρ}) :=
    (contOn_sqrt.comp continuousOn_fst (fun p hp => hp.1)).mul
      (contOn_sqrt.comp continuousOn_snd (fun p hp => hp.2))
  refine (contOn_traceNorm 1).comp h1 ?_
  intro p hp
  exact rf_spectrum hp.1 hp.2


section Main

open scoped Matrix.Norms.L2Operator
open MeasureTheory

lemma density_iff (ρ : Matrix d d ℂ) : IsDensity ρ ↔ 0 ≤ ρ ∧ Matrix.trace ρ = 1 := by
  unfold IsDensity
  rw [Matrix.nonneg_iff_posSemidef]

lemma density_closed : IsClosed {ρ : Matrix d d ℂ | IsDensity ρ} := by
  have : {ρ : Matrix d d ℂ | IsDensity ρ} = {ρ | 0 ≤ ρ} ∩ {ρ | Matrix.trace ρ = 1} := by
    ext ρ; simp [density_iff]
  rw [this]
  exact CStarAlgebra.isClosed_nonneg.inter (isClosed_eq (continuous_id.matrix_trace) continuous_const)

lemma real_mix_density (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Matrix d d ℂ) (hx : IsDensity x) (hy : IsDensity y) : IsDensity (a • x + b • y) := by
  have := A5Bures.mix_density a b ha hb hab x y hx hy
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact this

lemma main_C10 (τ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ρ₁ ρ₂ : ℝ → Matrix d d ℂ)
    (hc₁ : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn ρ₂ (Set.Icc 0 τ))
    (hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₁ t)) (hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₂ t)) :
    ∃ t ∈ Set.Icc 0 τ, WildeQIT.traceNorm (CFC.sqrt (ρ₁ t) * CFC.sqrt (ρ₂ t)) ≤
      WildeQIT.traceNorm (CFC.sqrt (matIntegral μ ρ₁) * CFC.sqrt (matIntegral μ ρ₂)) := by
  set D := {ρ : Matrix d d ℂ | IsDensity ρ} with hDdef
  set rf : Matrix d d ℂ × Matrix d d ℂ → ℝ :=
    fun p => WildeQIT.traceNorm (CFC.sqrt p.1 * CFC.sqrt p.2) with hrf
  have hrfc : ContinuousOn rf (D ×ˢ D) := contOn_rf
  -- the interval is nonempty
  have hne : (Set.Icc (0 : ℝ) τ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty, measure_univ] at hμ
    exact one_ne_zero hμ
  -- the path and its minimum
  set F : ℝ → Matrix d d ℂ × Matrix d d ℂ := fun t => (ρ₁ t, ρ₂ t) with hF
  have hFc : ContinuousOn F (Set.Icc 0 τ) := hc₁.prodMk hc₂
  have hFD : Set.MapsTo F (Set.Icc 0 τ) (D ×ˢ D) := fun t ht => ⟨hd₁ t ht, hd₂ t ht⟩
  have hfc : ContinuousOn (rf ∘ F) (Set.Icc 0 τ) := hrfc.comp hFc hFD
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hfc
  set m := rf (F t₀) with hm
  refine ⟨t₀, ht₀, ?_⟩
  -- the superlevel set
  set S := {p : Matrix d d ℂ × Matrix d d ℂ | p ∈ D ×ˢ D ∧ m ≤ rf p} with hS
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨hx1, hx2⟩, hxm⟩ := hx
    obtain ⟨⟨hy1, hy2⟩, hym⟩ := hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact real_mix_density a b ha hb hab _ _ hx1 hy1
    · exact real_mix_density a b ha hb hab _ _ hx2 hy2
    · have hcc := A5Bures.rf_concave a b ha hb hab x.1 y.1 x.2 y.2 hx1 hy1 hx2 hy2
      have e : rf (a • x + b • y) = WildeQIT.traceNorm (CFC.sqrt ((a : ℂ) • x.1 + (b : ℂ) • y.1) *
          CFC.sqrt ((a : ℂ) • x.2 + (b : ℂ) • y.2)) := by
        simp only [hrf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          ← Complex.coe_smul]
      rw [e]
      calc m = a * m + b * m := by rw [← add_mul, hab, one_mul]
        _ ≤ a * rf x + b * rf y := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hxm ha
            · exact mul_le_mul_of_nonneg_left hym hb
        _ ≤ _ := hcc
  have hSclosed : IsClosed S := by
    have := hrfc.preimage_isClosed_of_isClosed (density_closed.prod density_closed)
      (isClosed_Ici (a := m))
    exact this
  -- the path stays in `S` almost everywhere
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) τ := by
    rw [ae_iff]
    exact hμ
  have hFS : ∀ᵐ t ∂μ, F t ∈ S := by
    filter_upwards [hae] with t ht
    exact ⟨hFD ht, hmin ht⟩
  -- integrability
  have hrestr : μ.restrict (Set.Icc 0 τ) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hFmeas : AEStronglyMeasurable F μ := by
    rw [← hrestr]
    exact hFc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
  have hFint : Integrable F μ := by
    refine Integrable.of_bound hFmeas C ?_
    filter_upwards [hae] with t ht
    exact hC t ht
  have hmem := hSconv.integral_mem hSclosed hFS hFint
  -- identify the integral
  have h1int : Integrable ρ₁ μ := hFint.fst
  have h2int : Integrable ρ₂ μ := hFint.snd
  have hmat : ∀ (ρ : ℝ → Matrix d d ℂ), Integrable ρ μ → ∫ t, ρ t ∂μ = matIntegral μ ρ := by
    intro ρ hρ
    ext i j
    unfold matIntegral
    rw [Matrix.of_apply]
    let L : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact (L.integral_comp_comm hρ).symm
  have hint : ∫ t, F t ∂μ = (matIntegral μ ρ₁, matIntegral μ ρ₂) := by
    rw [hF, integral_pair h1int h2int, hmat ρ₁ h1int, hmat ρ₂ h2int]
  rw [hint] at hmem
  exact hmem.2

end Main

end C10Aux

open PlanckThermal MeasureTheory in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (τ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ρ₁ ρ₂ : ℝ → Matrix d d ℂ)
    (hc₁ : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn ρ₂ (Set.Icc 0 τ))
    (hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₁ t)) (hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₂ t)) :
    ∃ t ∈ Set.Icc 0 τ,
      buresAngle (matIntegral μ ρ₁) (matIntegral μ ρ₂) ^ 2 ≤ buresAngle (ρ₁ t) (ρ₂ t) ^ 2 := by
  obtain ⟨t₀, ht₀, hle⟩ := C10Aux.main_C10 τ μ hμ ρ₁ ρ₂ hc₁ hc₂ hd₁ hd₂
  refine ⟨t₀, ht₀, ?_⟩
  rw [A5Bures.buresAngle_eq, A5Bures.buresAngle_eq]
  have h := Real.arccos_le_arccos hle
  exact pow_le_pow_left₀ (Real.arccos_nonneg _) h 2
