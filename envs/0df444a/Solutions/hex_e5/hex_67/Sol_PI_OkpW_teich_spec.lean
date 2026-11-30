-- Prove2me | solution 1 for PI.OkpW.teich_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:45:22.305301+00:00
-- url     : https://prove2.me/submissions/0fd7155a-efbf-44c9-a049-266d2eac2bcb

import Mathlib
import Definitions.hex_f5.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_CFrob
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Theorems.hex_33.hex_dd.Thm_PI_OkpW_ultra_limit
import Theorems.hex_ab.hex_5e.Thm_PI_OkpW_pinv_lt_one
import Theorems.hex_34.hex_a5.Thm_PI_OkpW_pinv_nonneg
import Theorems.hex_21.hex_15.Thm_PI_OkpW_tseq_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b) (a : 𝓞 K) :
    Tendsto (tseq τ a) atTop (𝓝 (teich τ a)) ∧
      ∀ k, ‖teich τ a - tseq τ a k‖ ≤ (p : ℝ)⁻¹ ^ (k + 1) :=
  ultra_limit (tseq τ a) pinv_nonneg pinv_lt_one (tseq_step τ hq a)
end PI.OkpW
