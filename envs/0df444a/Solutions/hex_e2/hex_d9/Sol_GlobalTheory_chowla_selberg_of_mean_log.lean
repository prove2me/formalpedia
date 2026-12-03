-- Prove2me | solution 1 for GlobalTheory.chowla_selberg_of_mean_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:36.718836+00:00
-- url     : https://prove2.me/submissions/3dc95b61-e8a2-4bb8-afe9-1691414e892d

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_e2.hex_4d.Thm_GlobalTheory_two_mul_deg_lineHerm_different
import Theorems.hex_ed.hex_53.Thm_GlobalTheory_rootDiscr_eq_sqrt
import Theorems.hex_b2.hex_26.Thm_GlobalTheory_chowla_selberg_eta
import Theorems.hex_83.hex_c1.Thm_GlobalTheory_exists_isIdealClassPoint
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
open AlgebraicGeometry CategoryTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
variable {d : ℕ} [NeZero d] {K : Type} [Field K] [NumberField K]
namespace GlobalTheory
theorem _root_.solution (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d)
    {χ : DirichletCharacter ℂ d} (hχ : IsKroneckerChar χ) {M : Type} [Field M] [NumberField M]
    (n : (M →+* ℂ) → ℝ) (hn : ∀ s, 0 < n s)
    (h : ∀ (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → ℍ), (∀ C, IsIdealClassPoint σ C (τ C)) →
      (∑ s, Real.log (n s)) / finrank ℚ M =
        (∑ C, -Real.log (4 * Real.pi * (τ C).im * ‖ModularForm.eta (τ C)‖ ^ 4)) / classNumber K) :
    ((-meanLog M n : ℝ) : ℂ) =
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / √d) : ℝ) - deriv χ.LFunction 1 / χ.LFunction 1 ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra K E] (𝔄 : FractionalIdeal (𝓞 E)⁰ E),
      𝔄 * conjFrac 𝔄 = (differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)⁻¹ →
      ∀ (L : Type) [Field L] [NumberField L] (j : M →+* L) (τ : E →+* L),
      ((2 * deg (lineHerm (fun s => n (s.comp j)) fun _ => hn _)
          (Submodule.span (𝓞 L) (τ '' (𝔄 * differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))) : ℝ) : ℂ) =
        (Real.eulerMascheroniConstant + Real.log (2 * Real.pi / rootDiscr E) : ℝ)
          - deriv χ.LFunction 1 / χ.LFunction 1 := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  choose τ hτ using exists_isIdealClassPoint h2 hD σ
  have h1 := chowla_selberg_eta h2 hD hd hχ σ hτ
  have h3 := h σ τ hτ
  rw [Finset.sum_neg_distrib, neg_div, ← neg_eq_iff_eq_neg] at h3
  rw [← h3] at h1
  refine ⟨h1, fun E _ _ _ _ 𝔄 h𝔄 L _ _ j τ => ?_⟩
  have h4 : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have h5 : 0 < rootDiscr E := Real.rpow_pos_of_pos (by exact_mod_cast abs_pos.2 (discr_ne_zero E)) _
  rw [two_mul_deg_lineHerm_different h𝔄 n hn, Complex.ofReal_sub, Complex.ofReal_add, meanLog, h1,
    rootDiscr_eq_sqrt h2 hD, Real.log_div (by positivity) h4.ne', Real.log_div (by positivity) h5.ne']
  push_cast
  ring
end GlobalTheory
