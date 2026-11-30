-- Prove2me | solution 1 for GlobalTheory.two_mul_deg_lineHerm_different
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:58:28.455654+00:00
-- url     : https://prove2.me/submissions/9f2eed3f-8870-47c9-8c9c-f56347273d97

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_e1.hex_6c.Thm_GlobalTheory_deg_lineHerm
import Theorems.hex_74.hex_3e.Thm_GlobalTheory_exists_fractionalIdeal_eq_span_image
import Theorems.hex_a4.hex_24.Thm_GlobalTheory_meanLog_comp
import Theorems.hex_bc.hex_dc.Thm_GlobalTheory_log_absNorm_conjFrac
import Theorems.hex_ab.hex_f7.Thm_GlobalTheory_log_rootDiscr_tower
import Theorems.hex_db.hex_84.Thm_GlobalTheory_conjFrac_ne_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {K E M L : Type} [Field K] [NumberField K] [Field E] [NumberField E] [IsCMField E] [Algebra K E]
  [Field M] [NumberField M] [Field L] [NumberField L]
namespace GlobalTheory
theorem _root_.solution {𝔄 : FractionalIdeal (𝓞 E)⁰ E}
    (h𝔄 : 𝔄 * conjFrac 𝔄 = (differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)⁻¹)
    (n : (M →+* ℂ) → ℝ) (hn : ∀ s, 0 < n s) (j : M →+* L) (τ : E →+* L) :
    2 * deg (lineHerm (fun s => n (s.comp j)) fun _ => hn _)
        (Submodule.span (𝓞 L) (τ '' (𝔄 * differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))) =
      -meanLog M n + Real.log (rootDiscr K) - Real.log (rootDiscr E) := by
  have h0 : (differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have h1 : 𝔄 ≠ 0 := left_ne_zero_of_mul (h𝔄 ▸ inv_ne_zero h0)
  have nz : ∀ {𝔞 : FractionalIdeal (𝓞 E)⁰ E}, 𝔞 ≠ 0 → (FractionalIdeal.absNorm 𝔞 : ℝ) ≠ 0 := fun h => by
    simpa using h
  obtain ⟨𝔠, h𝔠, e, h2⟩ := exists_fractionalIdeal_eq_span_image τ (mul_ne_zero h1 h0)
  have h3 := congrArg (fun 𝔞 => Real.log (FractionalIdeal.absNorm 𝔞 : ℚ)) h𝔄
  simp only [map_mul, map_inv₀, Rat.cast_mul, Rat.cast_inv, Real.log_inv] at h3
  rw [Real.log_mul (nz h1) (nz (conjFrac_ne_zero h1)), log_absNorm_conjFrac h1] at h3
  rw [map_mul, Rat.cast_mul, Real.log_mul (nz h1) (nz h0)] at h2
  rw [← e, deg_lineHerm _ _ h𝔠, meanLog_comp, neg_div, h2, log_rootDiscr_tower (E := K) (L := E)]
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at h3 ⊢
  linear_combination -h3 / (finrank ℚ E : ℝ)
end GlobalTheory
