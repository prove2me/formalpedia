-- Prove2me | Theorems.hex_1b.hex_0f.Thm_PI_RepsIndep_Tr_gmap_toO
-- name    : PI.RepsIndep.Tr.gmap_toO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:19:40.975052+00:00
-- url     : https://prove2.me/theorems/1b0faa06-c095-56fa-8fbe-2d72c34cd254
-- title:
--   Tr: gmap to O
-- statement:
--   The Tr construction uses the gmap to O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L52-L57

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

theorem PI.RepsIndep.Tr.gmap_toO (γ : S.V ≃ₗ[E] S.V) (U : Submodule E S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (toO S U) = toO S (U.map (γ : S.V →ₗ[E] S.V)) := by sorry
