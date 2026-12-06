-- Prove2me | solution 1 for GlobalTheory.matrix_descent_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:38:04.751612+00:00
-- url     : https://prove2.me/submissions/9d79ec6c-cd6e-4281-88cf-6c9a43ba61f7

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_29.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeDescentUnramified
import Definitions.hex_19.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixDescentUnramifiedDvr
import Theorems.hex_69.hex_56.Thm_GlobalTheory_MatrixDescent_exists_restrict
import Theorems.hex_a2.hex_fb.Thm_GlobalTheory_MatrixDescent_mem_span_iff_vecMul
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_MatrixDescent_rational_rows
import Theorems.hex_98.hex_e9.Thm_GlobalTheory_MatrixDescent_vecMul_mem_span
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_stable_lattice_descent_unramified
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.MatrixDescent
theorem solution (R K W K' : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing W]
    [IsDomain W] [IsDiscreteValuationRing W] [Field K'] [Algebra W K'] [IsFractionRing W K']
    [Algebra R W] [Algebra K K'] [Algebra R K'] [IsScalarTower R W K'] [IsScalarTower R K K']
    (hm : (maximalIdeal R).map (algebraMap R W) = maximalIdeal W) (D : Set (K' ≃ₐ[K] K'))
    (hD1 : ∀ σ ∈ D, ∀ x : W, ∃ y : W, σ (algebraMap W K' x) = algebraMap W K' y)
    (hD2 : ∀ σ ∈ D, ∀ x : W, ∃ y : W, σ.symm (algebraMap W K' x) = algebraMap W K' y)
    (hres : ∀ x : W, (∀ σ ∈ D, ∀ y : W, σ (algebraMap W K' x) = algebraMap W K' y →
      y - x ∈ maximalIdeal W) → ∃ r : R, x - algebraMap R W r ∈ maximalIdeal W)
    (n : ℕ) (g : Matrix (Fin n) (Fin n) K') (hg : IsUnit g.det)
    (hstab : ∀ σ ∈ D, ∃ h : Matrix (Fin n) (Fin n) W, g.map σ = h.map (algebraMap W K') * g) :
    ∃ (h : Matrix (Fin n) (Fin n) W) (k : Matrix (Fin n) (Fin n) K),
      IsUnit h.det ∧ k.map (algebraMap K K') = h.map (algebraMap W K') * g := by
  set iW := algebraMap W K' with hiW
  have hinjW : Function.Injective iW := IsFractionRing.injective W K'
  have hRK' : ∀ r : R, algebraMap R K' r = iW (algebraMap R W r) := fun r =>
    IsScalarTower.algebraMap_apply R W K' r
  have hRK'' : ∀ r : R, algebraMap R K' r = algebraMap K K' (algebraMap R K r) := fun r =>
    IsScalarTower.algebraMap_apply R K K' r
  have hinjR : Function.Injective (algebraMap R W) := by
    intro a b hab
    have h1 : algebraMap R K' a = algebraMap R K' b := by rw [hRK', hRK', hab]
    rw [hRK'', hRK''] at h1
    exact IsFractionRing.injective R K ((algebraMap K K').injective h1)

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax : maximalIdeal W = Ideal.span {algebraMap R W ϖ} := by
    rw [← hm, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  have hirr : Irreducible (algebraMap R W ϖ) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax

  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (M := nonZeroDivisors W)
    (Finset.univ : Finset (Fin n × Fin n)) (fun p => g p.1 p.2)
  have hb0 : (b : W) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb0 hirr
  set c : R := ϖ ^ k with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero k hϖ.ne_zero
  have hcW : algebraMap R W c = (b : W) * u := by rw [hu, hcdef, map_pow]
  have hex : ∀ i j, ∃ w : W, iW w = algebraMap R K' c * g i j := by
    intro i j
    obtain ⟨w, hw⟩ := hb (i, j) (Finset.mem_univ _)
    refine ⟨u * w, ?_⟩
    rw [map_mul, hw, hRK', hcW, Algebra.smul_def, map_mul]
    ring
  choose g' hg' using hex
  have hcK'0 : algebraMap R K' c ≠ 0 := by
    rw [hRK']; exact fun h => hc0 (hinjR (hinjW (by rw [h, map_zero, map_zero])))
  have hdet' : (Matrix.of g').det ≠ 0 := by
    intro h0
    have : iW (Matrix.of g').det = (algebraMap R K' c) ^ n * g.det := by
      rw [RingHom.map_det]
      have e : iW.mapMatrix (Matrix.of g') = algebraMap R K' c • g := by
        ext i j; simp [hg']
      rw [e, Matrix.det_smul, Fintype.card_fin]
    rw [h0, map_zero] at this
    exact (mul_ne_zero (pow_ne_zero n hcK'0) hg.ne_zero) this.symm
  set G : Matrix (Fin n) (Fin n) W := Matrix.of g' with hGdef
  have hGmap : ∀ i j, iW (G i j) = algebraMap R K' c * g i j := fun i j => hg' i j
  set N := Submodule.span W (Set.range G) with hNdef

  obtain ⟨r, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hdet' hirr
  have hdN : ∀ w : Fin n → W, algebraMap R W (ϖ ^ r) • w ∈ N := by
    intro w
    have e : algebraMap R W (ϖ ^ r) • w = Matrix.vecMul ((v : W) • Matrix.vecMul w G.adjugate) G := by
      rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul,
        Matrix.vecMul_one, smul_smul, map_pow, ← hv, mul_comm]
    rw [e]; exact vecMul_mem_span G _
  have hlat : (maximalIdeal W) ^ r • (⊤ : Submodule W (Fin n → W)) ≤ N := by
    rw [Submodule.smul_le]
    intro x hx w _
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨t, rfl⟩ := hx
    rw [mul_smul, ← map_pow]
    exact hdN _

  have hτ : ∀ σ ∈ D, ∃ τ : W ≃ₐ[R] W, ∀ x : W, iW (τ x) = σ (iW x) := fun σ hσ =>
    exists_restrict R K W K' hinjW σ (hD1 σ hσ) (hD2 σ hσ)
  set D' : Set (W ≃ₐ[R] W) := {τ | ∃ σ ∈ D, ∀ x : W, iW (τ x) = σ (iW x)} with hD'def
  have hres' : ∀ x : W, (∀ τ ∈ D', τ x - x ∈ maximalIdeal W) →
      ∃ r : R, x - algebraMap R W r ∈ maximalIdeal W := by
    intro x hx
    apply hres x
    intro σ hσ y hy
    obtain ⟨τ, hτσ⟩ := hτ σ hσ
    have : τ x = y := hinjW (by rw [hτσ, hy])
    rw [← this]; exact hx τ ⟨σ, hσ, hτσ⟩
  have hstab' : ∀ τ ∈ D', ∀ w ∈ N, (fun i => τ (w i)) ∈ N := by
    rintro τ ⟨σ, hσ, hτσ⟩ w hw
    obtain ⟨h, hh⟩ := hstab σ hσ
    have hGτ : G.map τ = h * G := by
      ext i j
      apply hinjW
      rw [Matrix.map_apply, hτσ, hGmap, map_mul, Matrix.mul_apply, map_sum]
      have := congrFun (congrFun hh i) j
      rw [Matrix.map_apply, Matrix.mul_apply] at this
      rw [this, hRK'', AlgEquiv.commutes, ← hRK'', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hGmap, Matrix.map_apply]; ring
    obtain ⟨a, rfl⟩ := (mem_span_iff_vecMul G w).mp hw
    have e : (fun i => τ (Matrix.vecMul a G i)) =
        Matrix.vecMul (Matrix.vecMul (fun i => τ (a i)) h) G := by
      rw [Matrix.vecMul_vecMul, ← hGτ]
      funext i
      simp [Matrix.vecMul, dotProduct, map_sum]
    rw [e]; exact vecMul_mem_span G _
  have hspan := stable_lattice_descent_unramified R W hm D' hres' n r N hlat hstab'
  obtain ⟨A, h, hhu, hA⟩ :=
    rational_rows R W hinjR n G hdet' (ϖ ^ r) (pow_ne_zero r hϖ.ne_zero) hdN hspan
  refine ⟨h, (algebraMap R K c)⁻¹ • A.map (algebraMap R K), hhu, ?_⟩
  ext i j
  have e1 := congrFun (congrFun hA i) j
  rw [Matrix.map_apply, Matrix.mul_apply] at e1
  have e2 : algebraMap R K' (A i j) = algebraMap R K' c * (h.map iW * g) i j := by
    rw [hRK', e1, map_sum, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hGmap, Matrix.map_apply]; ring
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_inv₀,
    ← hRK'', ← hRK'', e2]
  field_simp
