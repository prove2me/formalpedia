-- Prove2me | solution 1 for PlanckThermal.eq_C9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:30.458754+00:00
-- url     : https://prove2.me/submissions/a4ac241b-1231-49b1-9fa7-1dba57b3e739

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Theorems.hex_67.hex_7c.Thm_WildeQIT_Gentle_theorem_9_2_1

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PTBures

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

end PTBures

open PlanckThermal in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (ρ₁ ρ₂ ω₁ ω₂ : Matrix d d ℂ)
    (hρ₁ : IsDensity ρ₁) (hρ₂ : IsDensity ρ₂) (hω₁ : IsDensity ω₁) (hω₂ : IsDensity ω₂) (ε : ℝ)
    (h₁ : buresAngle ρ₁ ω₁ ≤ ε) (h₂ : buresAngle ρ₂ ω₂ ≤ ε) :
    buresAngle ω₁ ω₂ - 2 * ε ≤ buresAngle ρ₁ ρ₂ := by
  have dρ₁ : WildeQIT.IsDensityOperator ρ₁ := ⟨hρ₁.1, hρ₁.2⟩
  have dρ₂ : WildeQIT.IsDensityOperator ρ₂ := ⟨hρ₂.1, hρ₂.2⟩
  have dω₁ : WildeQIT.IsDensityOperator ω₁ := ⟨hω₁.1, hω₁.2⟩
  have dω₂ : WildeQIT.IsDensityOperator ω₂ := ⟨hω₂.1, hω₂.2⟩
  have t1 := PTBures.buresAngle_triangle ω₁ ρ₁ ω₂ dω₁ dρ₁ dω₂
  have t2 := PTBures.buresAngle_triangle ρ₁ ρ₂ ω₂ dρ₁ dρ₂ dω₂
  have s1 := PTBures.buresAngle_symm ω₁ ρ₁ dω₁ dρ₁
  linarith
