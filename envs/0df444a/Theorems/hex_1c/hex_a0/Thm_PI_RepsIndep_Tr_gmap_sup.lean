-- Prove2me | Theorems.hex_1c.hex_a0.Thm_PI_RepsIndep_Tr_gmap_sup
-- name    : PI.RepsIndep.Tr.gmap_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:24:58.932127+00:00
-- url     : https://prove2.me/theorems/1ca061eb-a973-5fda-82f4-9e858b5c47f5
-- title:
--   Tr: gmap sup
-- statement:
--   The Tr construction uses the gmap sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L38-L40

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

theorem PI.RepsIndep.Tr.gmap_sup (γ : S.V ≃ₗ[E] S.V) (A B : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap γ (A ⊔ B) = Formalism.HermitianLatticesTheory.gmap γ A ⊔ Formalism.HermitianLatticesTheory.gmap γ B := by sorry
