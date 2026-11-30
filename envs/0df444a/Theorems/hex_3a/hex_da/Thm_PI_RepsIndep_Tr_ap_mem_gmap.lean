-- Prove2me | Theorems.hex_3a.hex_da.Thm_PI_RepsIndep_Tr_ap_mem_gmap
-- name    : PI.RepsIndep.Tr.ap_mem_gmap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:19:41.490061+00:00
-- url     : https://prove2.me/theorems/3ada4087-3ffa-58ad-b264-a5fe3be15cda
-- title:
--   Tr: ap mem gmap
-- statement:
--   The Tr construction uses the ap mem gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L21-L23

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

theorem PI.RepsIndep.Tr.ap_mem_gmap {γ : S.V ≃ₗ[E] S.V} {L : Submodule (𝓞 E) S.V} {x : S.V} :
    γ x ∈ Formalism.HermitianLatticesTheory.gmap γ L ↔ x ∈ L := by sorry
