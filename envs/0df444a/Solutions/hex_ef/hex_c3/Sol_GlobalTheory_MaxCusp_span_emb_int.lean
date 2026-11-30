-- Prove2me | solution 1 for GlobalTheory.MaxCusp.span_emb_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:26.543441+00:00
-- url     : https://prove2.me/submissions/8091bf6a-600a-459e-a601-e46fb2bde8e9

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_52.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientLattice_span_fixed_integral_real_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution : Submodule.span ℝ {z : X.Ψ → ℂ | ∃ γ : E, IsIntegral ℤ γ ∧
    z = fun τ => τ.1 γ} = ⊤ := by
  set V := Submodule.span ℝ {z : X.Ψ → ℂ | ∃ γ : E, IsIntegral ℤ γ ∧ z = fun τ => τ.1 γ}
  have key : ∀ η : E, IsIntegral ℤ η → ∀ p : X.Ψ → ℝ, (fun τ : X.Ψ => τ.1 η * p τ) ∈ V := by
    intro η hη p
    have hp : p ∈ Submodule.span ℝ {p : X.Ψ → ℝ | ∃ a : E, cc a = a ∧ IsIntegral ℤ a ∧
      p = fun τ => (τ.1 a).re} := by rw [FourierCoefficientLattice.span_fixed_integral_real_parts]; trivial
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, hai, rfl⟩ := hx
      refine Submodule.subset_span ⟨η * a, hη.mul hai, funext fun τ => ?_⟩
      rw [map_mul, ← RealEmbeddingCharacters.emb_real ha]
    | zero => convert V.zero_mem using 1; funext τ; simp
    | add x y _ _ hx hy => convert V.add_mem hx hy using 1; funext τ; simp [mul_add]
    | smul c x _ hx => convert V.smul_mem c hx using 1; funext τ; simp; ring
  obtain ⟨η, hηcc, hηi, hηne⟩ : ∃ η : E, cc η = -η ∧ IsIntegral ℤ η ∧ η ≠ 0 := by
    have halg : IsAlgebraic ℤ X.ξ0 :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic X.ξ0)
    obtain ⟨k, hk, hki⟩ := halg.exists_integral_multiple
    refine ⟨k • X.ξ0, ?_, hki, smul_ne_zero hk X.ξ0_ne⟩
    rw [show cc (k • X.ξ0) = k • cc X.ξ0 from map_zsmul _ k _, X.ξ0_im, smul_neg]
  have hre : ∀ τ : E →+* ℂ, (τ η).re = 0 := fun τ => by
    have h := emb_cc τ η
    rw [hηcc, map_neg] at h
    have := congrArg Complex.re h
    simp at this
    linarith
  have him : ∀ τ : E →+* ℂ, (τ η).im ≠ 0 := fun τ h =>
    hηne ((map_eq_zero τ).1 (Complex.ext (hre τ) h))
  refine eq_top_iff.2 fun z _ => ?_
  convert V.add_mem (key 1 isIntegral_one fun τ => (z τ).re)
    (key η hηi fun τ => (z τ).im / (τ.1 η).im) using 1
  funext τ
  have := him τ.1
  apply Complex.ext
  · simp only [Pi.add_apply, map_one, one_mul, add_re, ofReal_re, mul_re, hre, ofReal_im]; ring
  · simp only [Pi.add_apply, map_one, one_mul, add_im, ofReal_re, mul_im, hre, ofReal_im]
    field_simp
    ring
end GlobalTheory.MaxCusp
