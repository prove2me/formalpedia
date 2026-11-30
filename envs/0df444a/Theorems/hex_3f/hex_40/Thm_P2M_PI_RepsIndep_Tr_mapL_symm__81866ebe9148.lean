-- Prove2me | Theorems.hex_3f.hex_40.Thm_P2M_PI_RepsIndep_Tr_mapL_symm__81866ebe9148
-- name    : P2M_PI_RepsIndep_Tr_mapL_symm__81866ebe9148
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:49.849319+00:00
-- url     : https://prove2.me/theorems/3f408ae4-ac7e-5eed-a8e8-b11692083fee
-- title:
--   P2 M PI Reps Indep Tr map L symm  81866ebe9148: P2 M PI Reps Indep Tr map L symm  81866ebe9148
-- statement:
--   The P2 M PI Reps Indep Tr map L symm  81866ebe9148 construction uses the P2 M PI Reps Indep Tr map L symm  81866ebe9148 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/GmapInjective.lean#L141-L148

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
variable {r : ℕ}

theorem P2M_PI_RepsIndep_Tr_mapL_symm__81866ebe9148 {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hγ' : γ.symm ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : LFlag S r T) : mapL γ hγ (mapL γ.symm hγ' F) = F := by sorry

alias «PI».«RepsIndep».«Tr».«mapL_symm'» := P2M_PI_RepsIndep_Tr_mapL_symm__81866ebe9148
