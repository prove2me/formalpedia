-- Prove2me | Theorems.hex_11.hex_19.Thm_PI_RepsIndep_Tr_lf_map
-- name    : PI.RepsIndep.Tr.lf_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:48:22.740129+00:00
-- url     : https://prove2.me/theorems/1119d280-67cf-5f50-873e-44128e1915f6
-- title:
--   Tr: lf map
-- statement:
--   The Tr construction uses the lf map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/FrameOKMap.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/FrameOKMap.lean#L96-L103

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem PI.RepsIndep.Tr.lf_map {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) {γ₀ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ₀ ∈ stabF D F0)
    (hfix : ∀ a, γ₀ (F0.e a) = F0.e a) : mapL γ₀ hγ.1 (lf D F0) = lf D F0 := by sorry
