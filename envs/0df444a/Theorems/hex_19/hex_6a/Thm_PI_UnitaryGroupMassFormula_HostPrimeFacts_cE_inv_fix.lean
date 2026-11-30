-- Prove2me | Theorems.hex_19.hex_6a.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_cE_inv_fix
-- name    : PI.UnitaryGroupMassFormula.HostPrimeFacts.cE_inv_fix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:53:21.518954+00:00
-- url     : https://prove2.me/theorems/196a5fe6-69eb-5acf-bea1-680641a6d58c
-- title:
--   Host Prime Facts: c E inv fix
-- statement:
--   The Host Prime Facts construction uses the c E inv fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HostPrimeSplitting/DSplit.lean#L38-L44

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Ideal
open scoped Pointwise
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostPrimeFacts
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R)

theorem PI.UnitaryGroupMassFormula.HostPrimeFacts.cE_inv_fix (x : 𝓞 H.F) :
    (cE H)⁻¹ • algebraMap (𝓞 H.F) (𝓞 H.E) x = algebraMap (𝓞 H.F) (𝓞 H.E) x := by sorry
