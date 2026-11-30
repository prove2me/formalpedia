-- Prove2me | Theorems.hex_1c.hex_4f.Thm_P2M_PI_RepsIndep_Tr_frame_mapL__66001355db2c
-- name    : P2M_PI_RepsIndep_Tr_frame_mapL__66001355db2c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:36.513979+00:00
-- url     : https://prove2.me/theorems/1c4fdeae-0305-571d-8806-da977896bef6
-- title:
--   P2 M PI Reps Indep Tr frame map L  66001355db2c: P2 M PI Reps Indep Tr frame map L  66001355db2c
-- statement:
--   The P2 M PI Reps Indep Tr frame map L  66001355db2c construction uses the P2 M PI Reps Indep Tr frame map L  66001355db2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L42-L44

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_RepsIndep_Tr_frame_mapL__66001355db2c {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (F : LFlag S r T) :
    frame (mapL γ hγ F) = fun i => γ (frame F i) := by sorry

alias «PI».«RepsIndep».«Tr».«frame_mapL'» := P2M_PI_RepsIndep_Tr_frame_mapL__66001355db2c
