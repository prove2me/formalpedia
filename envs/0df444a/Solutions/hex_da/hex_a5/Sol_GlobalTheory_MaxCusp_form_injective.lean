-- Prove2me | solution 1 for GlobalTheory.MaxCusp.form_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:37:45.431867+00:00
-- url     : https://prove2.me/submissions/6778a89c-bfd5-447c-9e30-4072dcc7d48a

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_77.hex_cb.Thm_GlobalTheory_MaxCusp_form_apply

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
theorem _root_.solution : Function.Injective (form X ∘ₗ (hermSub X.Ψ d).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro χ h
  have h1 := LinearMap.congr_fun h ⟨fun τ i k => conj (χ.1 τ i k), fun τ i k => by
    exact congrArg conj (χ.2 τ i k)⟩
  simp only [LinearMap.comp_apply, form_apply, pairR, Submodule.subtype_apply, Complex.mul_conj,
    LinearMap.zero_apply, Complex.re_sum, Complex.ofReal_re, mul_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at h1
  apply Subtype.ext
  funext τ i k
  have n := fun τ i k => Complex.normSq_nonneg (χ.1 τ i k)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => n τ i k).1 h1 τ (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => n τ i k).1 h2 i (Finset.mem_univ _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => n τ i k).1 h3 k (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.1 h4
end GlobalTheory.MaxCusp
