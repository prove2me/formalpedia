-- Prove2me | Theorems.hex_03.hex_37.Thm_PI_RepsIndep_Tr_smul_symm
-- name    : PI.RepsIndep.Tr.smul_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:48:23.139245+00:00
-- url     : https://prove2.me/theorems/03377452-d539-56dc-bc78-34cb53aa49ca
-- title:
--   Tr: smul symm
-- statement:
--   The Tr construction uses the smul symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L25-L26

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.RepsIndep.Tr.smul_symm (γ : S.V ≃ₗ[E] S.V) (s : 𝓞 E) (x : S.V) : γ.symm (s • x) = s • γ.symm x := by sorry
