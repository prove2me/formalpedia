-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_eq_zero_of_short_781cd913c8dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:28:26.316592+00:00
-- url     : https://prove2.me/submissions/931fbec3-14fd-4e2f-8b69-cc18c648ceb4

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_fd.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hermForm_smul_left_6fc858181623
import Theorems.hex_bd.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29
import Theorems.hex_b3.hex_de.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_hodgeNorm_smul_le_f037465463a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution (A : HermDatum Em Ψ N j) {P : Ψ → Matrix (Fin N) (Fin N) ℂ}
    (hP : A.IsWittPoint P) {vr : ℝ} (hvr : IntegralBasisBound Em vr) {v w : Fin N → Em} (hv : v ∈ A.L)
    (hw : w ∈ A.L) (hvs : A.hodgeNorm P v < (Real.sqrt vr)⁻¹) (hws : A.hodgeNorm P w < (Real.sqrt vr)⁻¹) :
    hermForm Em A.H v w = 0 := by
  obtain ⟨κ, _, a, hcard, hli, hbd⟩ := hvr
  have hvr0 : 0 < vr := by
    have h1 : 0 < (Real.sqrt vr)⁻¹ := lt_of_le_of_lt (Real.sqrt_nonneg _) hvs
    exact Real.sqrt_pos.mp (inv_pos.mp h1)
  have step : ∀ i, trForm Em A.ξ A.H ((a i : Em) • v) w = 0 := by
    intro i
    have hmem : (a i : Em) • v ∈ A.L := A.L.smul_mem (a i) hv
    obtain ⟨m, hm⟩ := (A.selfDual _).1 hmem w hw
    have hlt : |((trForm Em A.ξ A.H ((a i : Em) • v) w : ℚ) : ℝ)| < 1 := by
      refine lt_of_le_of_lt (abs_trForm_le A hP _ _) ?_
      have hnv := Real.sqrt_nonneg (A.hodgeNormSq P v)
      have hnw := Real.sqrt_nonneg (A.hodgeNormSq P w)
      calc A.hodgeNorm P ((a i : Em) • v) * A.hodgeNorm P w ≤ vr * A.hodgeNorm P v * A.hodgeNorm P w :=
            mul_le_mul_of_nonneg_right (hodgeNorm_smul_le A P _ (hbd i) v) hnw
        _ < vr * (Real.sqrt vr)⁻¹ * (Real.sqrt vr)⁻¹ :=
            mul_lt_mul'' (mul_lt_mul_of_pos_left hvs hvr0) hws (by positivity) hnw
        _ = 1 := by
            rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hvr0.le, mul_inv_cancel₀ hvr0.ne']
    rw [hm, Rat.cast_intCast] at hlt
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    rw [hm, hm0, Int.cast_zero]
  set t := hermForm Em A.H v w
  let conjQ : Em →ₗ[ℚ] Em := ((IsCMField.complexConj Em : Em →+* Em).toRatAlgHom).toLinearMap
  let φ : Em →ₗ[ℚ] ℚ := (Algebra.trace ℚ Em).comp ((LinearMap.mulRight ℚ (A.ξ * t)).comp conjQ)
  have hφ : ∀ b : Em, φ b = trForm Em A.ξ A.H (b • v) w := by
    intro b
    simp only [φ, conjQ, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
      RingHom.toRatAlgHom_apply, trForm, hermForm_smul_left, t]
    congr 1
    simp only [RingHom.coe_coe]
    ring
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  have hφ0 : φ = 0 := LinearMap.ext_on_range hspan fun i => by rw [hφ, LinearMap.zero_apply]; exact step i
  by_contra ht
  have hξt : A.ξ * t ≠ 0 := mul_ne_zero A.ξ_ne ht
  have h1 := LinearMap.congr_fun hφ0 (IsCMField.complexConj Em (A.ξ * t)⁻¹)
  simp only [φ, conjQ, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    RingHom.toRatAlgHom_apply, LinearMap.zero_apply, RingHom.coe_coe, IsCMField.complexConj_apply_apply,
    inv_mul_cancel₀ hξt] at h1
  rw [show (1 : Em) = algebraMap ℚ Em 1 from (map_one _).symm, Algebra.trace_algebraMap] at h1
  simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h1
  exact (Module.finrank_pos (R := ℚ) (M := Em)).ne' h1
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
