-- Prove2me | solution 1 for GlobalTheory.CM.CyclotomicTwentyEight.exists_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:59.206906+00:00
-- url     : https://prove2.me/submissions/39842e33-152e-4595-8e6a-9d5490c0128d

import Mathlib
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Theorems.hex_62.hex_a4.Thm_GlobalTheory_CM_CyclotomicTwentyEight_aeval_derivative
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_CM_CyclotomicTwentyEight_trace_dual
import Theorems.hex_33.hex_5c.Thm_GlobalTheory_CM_CyclotomicTwentyEight_norm_bt
import Theorems.hex_60.hex_6c.Thm_GlobalTheory_CM_CyclotomicTwentyEight_unit_eq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_b0.hex_f4.Thm_GlobalTheory_PrincipalDatum_exists_datum
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_QuadraticZeta_unit_eq
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Polynomial
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.CyclotomicTwentyEight
namespace GlobalTheory.CM.CyclotomicTwentyEight
theorem _root_.solution : ∃ D : Datum host, D.p = 1 ∧ D.q = 0 := by
  set c := IsCMField.complexConj CyclotomicFieldTwentyEight with hc
  have hN : (bt : CyclotomicFieldTwentyEight) * c (bt : CyclotomicFieldTwentyEight) * (host.rt : CyclotomicFieldTwentyEight) = ((-z + z ^ 3 - z ^ 9 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) * (dd : CyclotomicFieldTwentyEight) := by
    have := congrArg (algebraMap (𝓞 CyclotomicFieldTwentyEight) CyclotomicFieldTwentyEight) norm_bt
    rw [map_mul, map_mul, map_mul] at this
    exact this
  have hU : ((-z + z ^ 3 - z ^ 9 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) * ((z ^ 3 + z ^ 7 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) = 1 := by
    have := congrArg (algebraMap (𝓞 CyclotomicFieldTwentyEight) CyclotomicFieldTwentyEight) unit_eq
    rwa [map_mul, map_one] at this
  have hdd : (dd : CyclotomicFieldTwentyEight) ≠ 0 := by
    rw [← aeval_derivative]
    exact (Algebra.IsSeparable.isSeparable ℚ (z : CyclotomicFieldTwentyEight)).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hne : (bt : CyclotomicFieldTwentyEight) * c (bt : CyclotomicFieldTwentyEight) * (host.rt : CyclotomicFieldTwentyEight) ≠ 0 := by
    rw [hN]; exact mul_ne_zero (left_ne_zero_of_mul_eq_one hU) hdd
  have hb : (bt : CyclotomicFieldTwentyEight) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hcb : c (bt : CyclotomicFieldTwentyEight) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hrt : (host.rt : CyclotomicFieldTwentyEight) ≠ 0 := right_ne_zero_of_mul hne
  have hmem : ∀ y : CyclotomicFieldTwentyEight, y ∈ Submodule.span (𝓞 CyclotomicFieldTwentyEight) {(bt : CyclotomicFieldTwentyEight)⁻¹} ↔ ∃ a : 𝓞 CyclotomicFieldTwentyEight, (a : CyclotomicFieldTwentyEight) * (bt : CyclotomicFieldTwentyEight)⁻¹ = y :=
    fun y => Submodule.mem_span_singleton
  obtain ⟨D, -, hp, hq, -⟩ := PrincipalDatum.exists_datum CyclotomicFieldTwentyEight host (Submodule.span (𝓞 CyclotomicFieldTwentyEight) {(bt : CyclotomicFieldTwentyEight)⁻¹})
    (Submodule.fg_span_singleton _) (by simpa using hb) fun y => by
      have key := trace_dual ((bt : CyclotomicFieldTwentyEight)⁻¹ * c y / (host.rt : CyclotomicFieldTwentyEight))
      constructor
      · intro hy x hx
        obtain ⟨a, rfl⟩ := (hmem y).1 hy
        obtain ⟨b, rfl⟩ := (hmem x).1 hx
        have := key.2 ⟨host.bar a * (z ^ 3 + z ^ 7), by
          have e : ((host.bar a * (z ^ 3 + z ^ 7) : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) = c a * ((z ^ 3 + z ^ 7 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) := by
            rw [← host.bar_eq]; exact map_mul (algebraMap (𝓞 CyclotomicFieldTwentyEight) CyclotomicFieldTwentyEight) _ _
          rw [e, map_mul, map_inv₀]
          field_simp
          linear_combination -c a * ((z ^ 3 + z ^ 7 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) * hN - c a * (dd : CyclotomicFieldTwentyEight) * hU⟩ b
        rwa [← mul_div_assoc, ← mul_assoc] at this
      · intro hy
        obtain ⟨b, hb'⟩ := key.1 fun a => by
          have := hy _ ((hmem _).2 ⟨a, rfl⟩)
          rwa [← mul_div_assoc, ← mul_assoc]
        refine (hmem y).2 ⟨host.bar (b * (-z + z ^ 3 - z ^ 9)), c.injective ?_⟩
        have e : ((b * (-z + z ^ 3 - z ^ 9) : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) = b * ((-z + z ^ 3 - z ^ 9 : 𝓞 CyclotomicFieldTwentyEight) : CyclotomicFieldTwentyEight) :=
          map_mul (algebraMap (𝓞 CyclotomicFieldTwentyEight) CyclotomicFieldTwentyEight) _ _
        rw [map_mul, map_inv₀, host.bar_eq, IsCMField.complexConj_apply_apply, e]
        field_simp at hb' ⊢
        apply mul_right_cancel₀ hdd
        linear_combination -(b : CyclotomicFieldTwentyEight) * hN - c (bt : CyclotomicFieldTwentyEight) * hb'
  exact ⟨D, hp, hq⟩
end GlobalTheory.CM.CyclotomicTwentyEight
