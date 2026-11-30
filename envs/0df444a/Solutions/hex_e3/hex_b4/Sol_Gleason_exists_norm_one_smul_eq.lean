-- Prove2me | solution 1 for Gleason.exists_norm_one_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:32:37.23292+00:00
-- url     : https://prove2.me/submissions/cc8d2f16-175c-4aba-9bb3-387e7f6ef1cb

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution {x : Fin N → ℂ} (hx : x ≠ 0) :
    ∃ (r : ℝ) (v : EuclideanSpace ℂ (Fin N)), 0 < r ∧ ‖v‖ = 1 ∧ x = ((r : ℝ) : ℂ) • ⇑v := by
  set X : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 x with hX
  have hX0 : X ≠ 0 := by
    intro h
    apply hx
    have := congrArg (fun y : EuclideanSpace ℂ (Fin N) => (⇑y : Fin N → ℂ)) h
    simpa [hX] using this
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  refine ⟨‖X‖, ((‖X‖⁻¹ : ℝ) : ℂ) • X, hn, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · change x = ((‖X‖ : ℝ) : ℂ) • (((‖X‖⁻¹ : ℝ) : ℂ) • x)
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
end Gleason
