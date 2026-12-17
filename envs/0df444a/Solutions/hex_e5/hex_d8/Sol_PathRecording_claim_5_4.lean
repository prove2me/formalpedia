-- Prove2me | solution 1 for PathRecording.claim_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:59:51.007533+00:00
-- url     : https://prove2.me/submissions/ae8dcc80-e1ca-435b-b8fa-85948fd74292

import Mathlib
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Theorems.hex_b1.hex_bb.Thm_PathRecording_lemma_3_8

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open PathRecording
open Matrix MeasureTheory
open scoped InnerProductSpace

section dsch

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma dS_mul_dSH : S.doubleSchur * S.doubleSchurᴴ = 1 := by
  unfold SchurWeylData.doubleSchur
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.schur_coisometry]
  have h2 : S.schur.map star * (S.schur.map star)ᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun S.schur_coisometry i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    have e : ∑ k, star (S.schur i k) * star (star (S.schur j k)) =
        star (∑ k, S.schur i k * star (S.schur j k)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      ring
    rw [e, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2, Matrix.one_kronecker_one]


end dsch

section epr

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

/-- The double Schur index `|λ,X,T⟩ ⊗ |λ,Y,T⟩` attached to `(λ, X, Y)` and `T`. -/
private def emb (b : S.TabIdx) (T : Fin (S.dA b.1)) : S.SchurIdx × S.SchurIdx :=
  (⟨b.1, (b.2.1, T)⟩, ⟨b.1, (b.2.2, T)⟩)

private lemma tab_ext (b b' : S.TabIdx) :
    (b.1 = b'.1 ∧ (b.2.1 : ℕ) = b'.2.1 ∧ (b.2.2 : ℕ) = b'.2.2) ↔ b = b' := by
  constructor
  · rcases b with ⟨m, Y1, Y2⟩
    rcases b' with ⟨m', Y1', Y2'⟩
    rintro ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    subst h0
    rw [Fin.ext h1, Fin.ext h2]
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩

private lemma supp_iff (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) :
    (a.1.1 = b.1 ∧ a.2.1 = b.1 ∧ (a.1.2.1 : ℕ) = b.2.1 ∧ (a.2.2.1 : ℕ) = b.2.2 ∧
      (a.1.2.2 : ℕ) = a.2.2.2) ↔ ∃ T, a = emb S b T := by
  constructor
  · rcases a with ⟨⟨l1, X1, T1⟩, ⟨l2, X2, T2⟩⟩
    rcases b with ⟨m, Y1, Y2⟩
    rintro ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1
    subst h2
    refine ⟨T1, ?_⟩
    simp only [emb]
    rw [Fin.ext h3, Fin.ext h4, Fin.ext h5.symm]
  · rintro ⟨T, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma epr_emb (b b' : S.TabIdx) (T : Fin (S.dA b.1)) :
    S.eprIsometry (emb S b T) b' =
      if b = b' then ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ)⁻¹ else 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply, emb]
  by_cases h : b = b'
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, -, h3, h4, -⟩
    exact h ((tab_ext S b b').1 ⟨h1, h3, h4⟩)

private lemma epr_zero (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) (h : ¬ ∃ T, a = emb S b T) :
    S.eprIsometry a b = 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply]
  rw [if_neg]
  intro hc
  exact h ((supp_iff S a b).1 hc)

private lemma emb_inj (b : S.TabIdx) : Function.Injective (emb S b) := by
  intro T T' h
  have := congrArg (fun p : S.SchurIdx × S.SchurIdx => (p.1.2.2 : ℕ)) h
  simp only [emb] at this
  exact Fin.ext this

private lemma coef_sq (n : ℕ) (hn : 0 < n) :
    star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ = ((n : ℂ))⁻¹ := by
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [show star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ by
    simp [Complex.conj_ofReal]]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

private lemma eprH_epr : S.eprIsometryᴴ * S.eprIsometry = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb S b)))]
  · rw [Finset.sum_image (fun x _ y _ hxy => emb_inj S b hxy)]
    simp only [epr_emb, if_true]
    by_cases h : b = b'
    · subst h
      simp only [if_true, Matrix.one_apply_eq]
      rw [coef_sq _ (S.dA_pos b.1), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : (S.dA b.1 : ℂ) ≠ 0 := by exact_mod_cast (S.dA_pos b.1).ne'
      field_simp
    · simp [h, Matrix.one_apply_ne h]
  · intro a _ ha
    have : ¬ ∃ T, a = emb S b T := by
      rintro ⟨T, rfl⟩
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ T))
    rw [epr_zero S a b this]
    simp

private lemma epr_eprH : S.eprIsometry * S.eprIsometryᴴ = S.eprProjHat := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases ha : ∃ b T, a = emb S b T
  · obtain ⟨b, T, rfl⟩ := ha
    rw [Finset.sum_eq_single b]
    · rw [epr_emb, if_pos rfl]
      unfold SchurWeylData.eprIsometry SchurWeylData.eprProjHat
      simp only [Matrix.of_apply]
      by_cases hc : a'.1.1 = b.1 ∧ a'.2.1 = b.1 ∧ (a'.1.2.1 : ℕ) = b.2.1 ∧
          (a'.2.2.1 : ℕ) = b.2.2 ∧ (a'.1.2.2 : ℕ) = a'.2.2.2
      · rw [if_pos hc, if_pos ⟨rfl, hc.1.trans hc.2.1.symm, hc.1.symm, hc.2.2.1.symm,
          hc.2.2.2.1.symm, rfl, hc.2.2.2.2⟩]
        rw [mul_comm]
        exact coef_sq _ (S.dA_pos b.1)
      · rw [if_neg hc, if_neg]
        · simp
        · rintro ⟨-, h2, h3, h4, h5, -, h7⟩
          exact hc ⟨h3.symm, h2.symm.trans h3.symm, h4.symm, h5.symm, h7⟩
    · intro b' _ hb'
      rw [epr_emb, if_neg (Ne.symm hb')]
      simp
    · simp
  · push Not at ha
    have hz : ∀ b, S.eprIsometry a b = 0 := fun b => epr_zero S a b (by
      push Not; exact ha b)
    simp only [hz, zero_mul, Finset.sum_const_zero]
    unfold SchurWeylData.eprProjHat
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro ⟨h1, -, -, -, -, h6, -⟩
    obtain ⟨T, hT⟩ := (supp_iff S a ⟨a.1.1, (a.1.2.1, ⟨(a.2.2.1 : ℕ), by
      rw [h1]; exact a.2.2.1.isLt⟩)⟩).1 ⟨rfl, h1.symm, rfl, rfl, h6⟩
    exact ha _ T hT

end epr


section claim

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma gammaH_gamma : S.Gammaᴴ * S.Gamma = 1 := by
  unfold SchurWeylData.Gamma
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc S.eprIsometryᴴ * S.doubleSchur * (S.doubleSchurᴴ * S.eprIsometry)
      = S.eprIsometryᴴ * (S.doubleSchur * S.doubleSchurᴴ) * S.eprIsometry := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [dS_mul_dSH, Matrix.mul_one, eprH_epr]

private lemma gamma_gammaH : S.Gamma * S.Gammaᴴ = S.omega := by
  unfold SchurWeylData.Gamma SchurWeylData.omega
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc S.doubleSchurᴴ * S.eprIsometry * (S.eprIsometryᴴ * S.doubleSchur)
      = S.doubleSchurᴴ * (S.eprIsometry * S.eprIsometryᴴ) * S.doubleSchur := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [epr_eprH]

private lemma omega_gamma : S.omega * S.Gamma = S.Gamma := by
  rw [← gamma_gammaH, Matrix.mul_assoc, gammaH_gamma, Matrix.mul_one]

end claim

section l2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
  {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t)

private lemma coeff_orthonormal (b b' : S.TabIdx) :
    ⟪matrixCoeff μ S b, matrixCoeff μ S b'⟫_ℂ = if b = b' then 1 else 0 := by
  unfold matrixCoeff
  rw [ContinuousMap.inner_toLp]
  simp only [ContinuousMap.coe_mk]
  have h := PathRecording.lemma_3_8 μ S.dG S.irrep S.irrep_irreducible S.irrep_inequivalent
    b.1 b'.1 b.2.1 b.2.2 b'.2.1 b'.2.2
  have e : ∀ g : G, ((Real.sqrt (S.dG b'.1 : ℝ) : ℝ) : ℂ) * (S.irrep b'.1).mat g b'.2.2 b'.2.1 *
      (starRingEnd ℂ) (((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ) * (S.irrep b.1).mat g b.2.2 b.2.1) =
      (((Real.sqrt (S.dG b.1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (S.dG b'.1 : ℝ) : ℝ) : ℂ)) *
        (star ((S.irrep b.1).mat g b.2.2 b.2.1) * (S.irrep b'.1).mat g b'.2.2 b'.2.1) := by
    intro g
    rw [map_mul, Complex.conj_ofReal]
    simp only [RCLike.star_def]
    ring
  simp_rw [e]
  rw [integral_const_mul, h]
  by_cases hb : b = b'
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    intro hc
    exact hb ((tab_ext S b b').1 hc)

private lemma span_repr (f : Lp ℂ 2 μ) (hf : f ∈ matrixCoeffSpace μ S) :
    f = ∑ b, ⟪matrixCoeff μ S b, f⟫_ℂ • matrixCoeff μ S b := by
  unfold matrixCoeffSpace at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b', rfl⟩ := hx
    simp_rw [coeff_orthonormal]
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul a x _ hx =>
    simp_rw [inner_smul_right, mul_smul]
    rw [← Finset.smul_sum, ← hx]

private lemma trunc_sum (u : S.TabIdx → ℂ) :
    fourierTrunc μ S (∑ b, u b • matrixCoeff μ S b) = u := by
  funext b'
  unfold fourierTrunc
  rw [inner_sum]
  simp_rw [inner_smul_right, coeff_orthonormal]
  simp

end l2

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, Claim 5.4, p.64: "`Γ_t` is an isometry between `Tab_t` and the legal path
subspace `Im(Ω_{𝒜_t}) ⊂ Path_t`. As a result, we see that `Γ_t · F` is an isometry between
`F⁻¹(Tab_t)` and `Im(Ω_{𝒜_t})`." Stated as:
1. `Γ_t† Γ_t = I_{Tab_t}` and `Γ_t Γ_t† = Ω_{𝒜_t}` (computed on p.64);
2. `Γ_t F` preserves inner products on `F⁻¹(Tab_t)`;
3. `Γ_t F` maps `F⁻¹(Tab_t)` onto `Im(Ω_{𝒜_t})`.

**Formalization Note.** `F⁻¹(Tab_t)` is `matrixCoeffSpace μ S` and `Γ_t F` is `gammaF μ S`
(see the `fourier` definitions). Inner products on `Path_t` are `Σ_p \overline{u_p} v_p`. -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t) :
    S.Gammaᴴ * S.Gamma = 1 ∧
    S.Gamma * S.Gammaᴴ = S.omega ∧
    (∀ f ∈ matrixCoeffSpace μ S, ∀ f' ∈ matrixCoeffSpace μ S,
      star (gammaF μ S f) ⬝ᵥ gammaF μ S f' = ⟪f, f'⟫_ℂ) ∧
    gammaF μ S '' (matrixCoeffSpace μ S : Set (Lp ℂ 2 μ)) = Set.range (S.omega *ᵥ ·) := by
  refine ⟨gammaH_gamma S, gamma_gammaH S, ?_, ?_⟩
  · intro f _ f' hf'
    unfold gammaF
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, gammaH_gamma,
      Matrix.vecMul_one]
    conv_rhs => rw [span_repr μ S f' hf']
    rw [inner_sum]
    simp only [dotProduct, Pi.star_apply, fourierTrunc, inner_smul_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← inner_conj_symm f (matrixCoeff μ S b), RCLike.star_def]
    ring
  · ext v
    constructor
    · rintro ⟨f, -, rfl⟩
      refine ⟨S.Gamma *ᵥ fourierTrunc μ S f, ?_⟩
      show S.omega *ᵥ (S.Gamma *ᵥ fourierTrunc μ S f) = S.Gamma *ᵥ fourierTrunc μ S f
      rw [Matrix.mulVec_mulVec, omega_gamma]
    · rintro ⟨w, rfl⟩
      refine ⟨∑ b, (S.Gammaᴴ *ᵥ w) b • matrixCoeff μ S b, ?_, ?_⟩
      · exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      · show S.Gamma *ᵥ fourierTrunc μ S _ = S.omega *ᵥ w
        rw [trunc_sum, Matrix.mulVec_mulVec, gamma_gammaH]
