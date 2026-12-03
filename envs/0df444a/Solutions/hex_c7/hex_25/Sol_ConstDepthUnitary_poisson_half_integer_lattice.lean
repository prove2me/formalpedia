-- Prove2me | solution 1 for ConstDepthUnitary.poisson_half_integer_lattice
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T19:56:02.404346+00:00
-- url     : https://prove2.me/submissions/edf1fcd1-fc59-4bc1-bcf0-ec0c6a1c382f

import Mathlib
import Definitions.hex_00.hex_1a.Def_ConstDepthUnitary_latticePt
import Definitions.hex_4a.hex_7d.Def_ConstDepthUnitary_contF
import Theorems.hex_80.hex_6b.Thm_SchwartzMap_tsum_eq_tsum_fourier_euclideanSpace
open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 4000000

namespace ConstDepthUnitary.PoissonHalfAux

open MeasureTheory WithLp
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Lattice summability

The `ℓ^∞` lattice-summability lemmas below follow the accepted Prove2Me proof of
`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace` (transplanted from the FLT repository). -/

/-- The integer vector `n` as a point of `Fin N → ℝ` (sup norm). -/
def intVec {N : ℕ} (n : Fin N → ℤ) : Fin N → ℝ := fun i => (n i : ℝ)

theorem coe_basisFun_equivFun_symm {N : ℕ} (n : Fin N → ℤ) :
    ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.symm n :
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) : Fin N → ℝ) = intVec n := by
  classical
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.restrictScalars_apply,
    Pi.basisFun_apply]
  ext j
  simp only [intVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [zsmul_eq_mul]

theorem finrank_span_basisFun {N : ℕ} :
    Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) = N := by
  simpa using Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ)

theorem summable_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => ‖intVec n‖⁻¹ ^ k := by
  have hfin : Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) < k := by
    rw [finrank_span_basisFun]; exact hk
  have hL : Summable fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k :=
    ZLattice.summable_norm_pow_inv (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) k hfin
  have := ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
    (f := fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k))).mpr hL
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv_symm]
  congr 2
  exact congrArg norm (coe_basisFun_equivFun_symm n)

theorem summable_one_add_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖intVec n‖)⁻¹ ^ k := by
  have hsum := summable_norm_intVec_inv_pow (N := N) hk
  refine Summable.of_norm_bounded_eventually (g := fun n => ‖intVec n‖⁻¹ ^ k) hsum ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : Fin N → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec] using this
  have h1 : (1 + ‖intVec n‖)⁻¹ ^ k ≤ ‖intVec n‖⁻¹ ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (norm_pos_iff.mpr hne0) (by linarith [norm_nonneg (intVec n)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact h1

/-- The sup norm of `n` is at most the Euclidean norm of `latticePt n`. -/
theorem norm_intVec_le {N : ℕ} (n : Fin N → ℤ) : ‖intVec n‖ ≤ ‖latticePt n‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := PiLp.norm_apply_le (latticePt n) i
  simpa [latticePt, intVec] using this

theorem summable_one_add_norm_latticePt_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖latticePt n‖)⁻¹ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_one_add_norm_intVec_inv_pow (N := N) hk)
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ (by positivity) (by linarith [norm_intVec_le n])

/-- A Schwartz function is absolutely summable along every translate of the integer lattice. -/
theorem summable_norm_schwartz_add_latticePt {N : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) :
    Summable fun n : Fin N → ℤ => ‖g (x + latticePt n)‖ := by
  set k := N + 1
  set C := (2 : ℝ) ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have hsum := summable_one_add_norm_latticePt_inv_pow (N := N) (k := k) (Nat.lt_succ_self _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hsum.mul_left (C * (1 + ‖x‖) ^ k))
  have hdecay := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl g (x + latticePt n)
  rw [norm_iteratedFDeriv_zero] at hdecay
  have huni : 1 + ‖latticePt n‖ ≤ (1 + ‖x‖) * (1 + ‖x + latticePt n‖) := by
    have h1 : ‖latticePt n‖ ≤ ‖x‖ + ‖x + latticePt n‖ := by
      calc ‖latticePt n‖ = ‖x + latticePt n - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + latticePt n‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x + latticePt n‖ := add_comm _ _
    have h2 : 0 ≤ ‖x + latticePt n‖ := norm_nonneg _
    have h3 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hpos' : (0 : ℝ) < (1 + ‖latticePt n‖) ^ k := pow_pos (by positivity) _
  rw [mul_assoc, inv_pow, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hpos']
  calc ‖g (x + latticePt n)‖ * (1 + ‖latticePt n‖) ^ k
      ≤ ‖g (x + latticePt n)‖ * ((1 + ‖x‖) * (1 + ‖x + latticePt n‖)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) huni k
    _ = (1 + ‖x‖) ^ k * ((1 + ‖x + latticePt n‖) ^ k * ‖g (x + latticePt n)‖) := by
        rw [mul_pow]; ring
    _ ≤ (1 + ‖x‖) ^ k * C := by
        apply mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = C * (1 + ‖x‖) ^ k := by ring

/-! ### Scaling -/

/-- Scaling by a nonzero real as a continuous linear equivalence. -/
noncomputable def scaleEquiv {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 Δ hΔ)

theorem scaleEquiv_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (x : EuclideanSpace ℝ (Fin N)) :
    scaleEquiv Δ hΔ x = Δ • x := by
  simp [scaleEquiv, Units.smul_def]

/-- The Schwartz function `u ↦ g (Δ • u)`. -/
noncomputable def scaleS {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv Δ hΔ) g

theorem scaleS_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) : scaleS Δ hΔ g x = g (Δ • x) := by
  simp [scaleS, scaleEquiv_apply]

/-- Fourier transform of a dilation: `𝓕 (g (Δ • ·)) ξ = |Δ ^ N|⁻¹ • 𝓕 g (Δ⁻¹ • ξ)`. -/
theorem fourier_comp_smul {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (Δ : ℝ) (hΔ : Δ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (fun u => g (Δ • u)) ξ = |(Δ ^ N)⁻¹| • 𝓕 g (Δ⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h : (fun v : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪v, ξ⟫) • g (Δ • v)) =
      fun v => (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) (Δ • v) := by
    funext v
    simp only
    congr 3
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
  rw [h]
  have := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) Δ
  rw [finrank_euclideanSpace_fin] at this
  exact this

/-- `contF` in terms of Mathlib's `𝓕` (which has `2π` in the exponent). -/
theorem contF_eq_fourier {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (v : EuclideanSpace ℝ (Fin N)) :
    contF g v = (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • v) := by
  rw [contF, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The character value on the half-integer shift: `𝐞 ⟪n, ½·1⟫ = (-1) ^ Σ n`. -/
theorem fourierChar_half {N : ℕ} (n : Fin N → ℤ) :
    (𝐞 ⟪latticePt n, (WithLp.toLp 2 fun _ => (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin N))⟫ : ℂ) =
      (-1 : ℂ) ^ (∑ j, n j) := by
  have hin : ⟪latticePt n, (WithLp.toLp 2 fun _ => (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin N))⟫ =
      ((∑ j, n j : ℤ) : ℝ) / 2 := by
    rw [PiLp.inner_apply]
    simp only [latticePt, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hin, Real.fourierChar_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

end ConstDepthUnitary.PoissonHalfAux

open ConstDepthUnitary ConstDepthUnitary.PoissonHalfAux in
theorem solution {N : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (Δ : ℝ) (hΔ : 0 < Δ) :
    Summable (fun w : Fin N → ℤ => ‖f (latticePt w)‖) ∧
    Summable (fun w : Fin N → ℤ => ‖𝓕 f (latticePt w)‖) ∧
    Summable (fun w : Fin N → ℤ => ‖f (halfLatticePt Δ w)‖) ∧
    Summable (fun w : Fin N → ℤ => ‖contF f ((2 * Real.pi / Δ) • latticePt w)‖) ∧
    ((Δ ^ N / (2 * Real.pi) ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ∑' w : Fin N → ℤ, f (halfLatticePt Δ w) =
      ∑' w : Fin N → ℤ, (-1 : ℂ) ^ (∑ j, w j) * contF f ((2 * Real.pi / Δ) • latticePt w) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set x₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ) with hx₀
  have hhalf : ∀ w : Fin N → ℤ, halfLatticePt Δ w = Δ • (x₀ + latticePt w) := by
    intro w
    ext j
    simp [halfLatticePt, latticePt, hx₀]
    ring
  set g := scaleS Δ hΔ0 f with hg
  have hgx : ∀ w : Fin N → ℤ, f (halfLatticePt Δ w) = g (x₀ + latticePt w) := by
    intro w; rw [hhalf, hg, scaleS_apply]
  -- `contF f` on the dual lattice is a rescaled Schwartz function
  set h := scaleS Δ⁻¹ (inv_ne_zero hΔ0) (𝓕 f) with hh
  have hscale : ∀ w : Fin N → ℤ,
      (2 * Real.pi)⁻¹ • (2 * Real.pi / Δ) • latticePt w = Δ⁻¹ • latticePt w := by
    intro w
    rw [smul_smul]
    congr 1
    field_simp
  have hcontF : ∀ w : Fin N → ℤ, contF f ((2 * Real.pi / Δ) • latticePt w) =
      (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * h (0 + latticePt w) := by
    intro w
    rw [contF_eq_fourier, hscale, zero_add, hh, scaleS_apply, SchwartzMap.fourier_coe]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using summable_norm_schwartz_add_latticePt f 0
  · simpa using summable_norm_schwartz_add_latticePt (𝓕 f) 0
  · simp_rw [hgx]
    exact summable_norm_schwartz_add_latticePt g x₀
  · simp_rw [hcontF, norm_mul]
    exact (summable_norm_schwartz_add_latticePt h 0).mul_left _
  · -- Poisson summation for `g = f (Δ • ·)` at the shift `x₀`
    have key := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace g x₀
    have hL : ∀ n : Fin N → ℤ, g (x₀ + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) =
        f (halfLatticePt Δ n) := fun n => (hgx n).symm
    have hR : ∀ n : Fin N → ℤ, 𝓕 g (WithLp.toLp 2 (fun i ↦ (n i : ℝ))) *
        (𝐞 (inner ℝ (WithLp.toLp 2 (fun i ↦ (n i : ℝ)) : EuclideanSpace ℝ (Fin N)) x₀) : ℂ) =
        ((Δ ^ N)⁻¹ : ℂ) * ((-1 : ℂ) ^ (∑ j, n j) * 𝓕 (⇑f) (Δ⁻¹ • latticePt n)) := by
      intro n
      have hfg : (⇑g : EuclideanSpace ℝ (Fin N) → ℂ) = fun u => f (Δ • u) := by
        funext u; rw [hg, scaleS_apply]
      have h1 := fourierChar_half (N := N) n
      rw [SchwartzMap.fourier_coe, hfg]
      change 𝓕 (fun u => f (Δ • u)) (latticePt n) * (𝐞 (inner ℝ (latticePt n) x₀) : ℂ) = _
      rw [fourier_comp_smul _ _ hΔ0, h1, abs_of_pos (by positivity), Complex.real_smul]
      push_cast
      ring
    simp only [hL, hR] at key
    rw [key, tsum_mul_left]
    simp_rw [hcontF, zero_add]
    have hR2 : ∀ w : Fin N → ℤ, (-1 : ℂ) ^ (∑ j, w j) *
        ((((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * h (latticePt w)) =
        (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (∑ j, w j) * 𝓕 (⇑f) (Δ⁻¹ • latticePt w)) := by
      intro w
      rw [hh, scaleS_apply, SchwartzMap.fourier_coe]
      ring
    simp_rw [hR2]
    rw [tsum_mul_left, ← mul_assoc]
    congr 1
    have hpow : (2 * Real.pi) ^ (-(N : ℝ) / 2) = ((2 * Real.pi) ^ ((N : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity)]
    rw [hpow]
    have hΔN : (Δ ^ N : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero N hΔ0
    have hpos : ((2 * Real.pi) ^ ((N : ℝ) / 2) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
