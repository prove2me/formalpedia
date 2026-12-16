-- Prove2me | solution 1 for GlobalTheory.T.exists_nat_posDef_add_nsmul_posDef_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:41:30.670772+00:00
-- url     : https://prove2.me/submissions/a2e0ad98-7b67-466b-8fc7-4f8d7239629b

import Mathlib
import Definitions.hex_3a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitian
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_df.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitianStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : ∀ (g : ℕ) (H₀ Hm : Matrix (Fin g) (Fin g) ℂ),
    (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ H₀.mulVec (star z)).re) →
    ∃ n : ℕ, ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ (Hm + n • H₀).mulVec (star z)).re := by
  intro g H₀ Hm hH
  let f : Matrix (Fin g) (Fin g) ℂ → (Fin g → ℂ) → ℝ := fun H z => (z ⬝ᵥ H.mulVec (star z)).re
  have hcont : ∀ H : Matrix (Fin g) (Fin g) ℂ, Continuous (f H) := by
    intro H
    simp only [f, dotProduct, Matrix.mulVec]
    fun_prop
  have hscale : ∀ H (t : ℝ) w, f H ((t:ℂ) • w) = t^2 * f H w := by
    intro H t w
    simp only [f, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← _root_.mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  have hsplit : ∀ (n : ℕ) v, (v ⬝ᵥ (Hm + n • H₀).mulVec (star v)).re = f Hm v + n * f H₀ v := by
    intro n v
    simp only [f]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, nsmul_eq_mul]
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · exact ⟨0, fun z hz => absurd (Subsingleton.elim z 0) hz⟩
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℂ) 1) := isCompact_sphere 0 1
  have hKne : (Metric.sphere (0 : Fin g → ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨w0, hw0K, hw0⟩ := hK.exists_isMinOn hKne (hcont H₀).continuousOn
  obtain ⟨w1, hw1K, hw1⟩ := hK.exists_isMinOn hKne (hcont Hm).continuousOn
  have hc : 0 < f H₀ w0 := hH w0 (by intro h; rw [h] at hw0K; simp at hw0K)
  obtain ⟨n, hn⟩ := exists_nat_gt (-(f Hm w1) / f H₀ w0)
  refine ⟨n, fun z hz => ?_⟩
  rw [hsplit]
  have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set w := ((‖z‖⁻¹ : ℝ) : ℂ) • z with hw
  have hwK : w ∈ Metric.sphere (0 : Fin g → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, hw, norm_smul]
    simp [hr0.ne']
  have hzw : z = ((‖z‖ : ℝ) : ℂ) • w := by
    rw [hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]
  have a1 : f Hm w1 ≤ f Hm w := hw1 hwK
  have a0 : f H₀ w0 ≤ f H₀ w := hw0 hwK
  have hn' : -(f Hm w1) < n * f H₀ w0 := by rwa [div_lt_iff₀ hc] at hn
  have hpos : 0 < f Hm w + n * f H₀ w := by
    have : (n:ℝ) * f H₀ w0 ≤ n * f H₀ w := mul_le_mul_of_nonneg_left a0 (Nat.cast_nonneg n)
    linarith
  have e : ∀ H, f H z = ‖z‖^2 * f H w := by
    intro H
    conv_lhs => rw [hzw]
    exact hscale H _ w
  rw [e Hm, e H₀]
  have := mul_pos (pow_pos hr0 2) hpos
  nlinarith
