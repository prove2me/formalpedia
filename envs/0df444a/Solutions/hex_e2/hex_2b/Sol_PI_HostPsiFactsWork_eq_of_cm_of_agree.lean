-- Prove2me | solution 1 for PI.HostPsiFactsWork.eq_of_cm_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:34.489886+00:00
-- url     : https://prove2.me/submissions/5e08fac1-4b42-4a7c-905d-8f875d0247ff

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Theorems.hex_a5.hex_dd.Thm_PI_HostPsiFactsWork_host_sqd_ne_zero
import Theorems.hex_2c.hex_67.Thm_PI_HostPsiFactsWork_conj_conj
import Theorems.hex_91.hex_90.Thm_PI_HostPsiFactsWork_conj_bE
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_25.hex_6a.Thm_Formalism_FrobeniusOrbits_conjE_mem_hostF_iff
import Theorems.hex_9c.hex_b2.Thm_Formalism_HC_HostAx_conjE_mem_hostF_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}
namespace PI.HostPsiFactsWork
theorem _root_.solution (H : Host R) (φ ψ : H.E →+* ℂ)
    (hφ : φ ∈ H.cmType) (hψ : ψ ∈ H.cmType)
    (hF : ∀ x ∈ H.F, φ x = ψ x) : φ = ψ := by
  have hb0 := host_sqd_ne_zero H
  have hcb := conj_bE H
  have hcc := conj_conj H
  set c := H.conj with hc
  set b := H.sqd with hb
  ext x
  have hu : (x + c x) / 2 ∈ H.F := by
    apply (H.conjE_mem_hostF_iff _).2
    rw [← hc, map_div₀, map_add, hcc, map_ofNat]
    ring
  have hv : (x - c x) / (2 * b) ∈ H.F := by
    apply (H.conjE_mem_hostF_iff _).2
    rw [← hc, map_div₀, map_sub, map_mul, hcc, map_ofNat, hcb, mul_neg, div_neg, ← neg_div,
      neg_sub]
  have hx : x = (x + c x) / 2 + (x - c x) / (2 * b) * b := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hb0]
    ring
  have hφb : φ b = Complex.I * (Real.sqrt (H.d : ℝ) : ℂ) := hφ
  have hψb : ψ b = Complex.I * (Real.sqrt (H.d : ℝ) : ℂ) := hψ
  rw [hx, map_add, map_add, map_mul, map_mul, hF _ hu, hF _ hv, hφb, hψb]
end PI.HostPsiFactsWork
