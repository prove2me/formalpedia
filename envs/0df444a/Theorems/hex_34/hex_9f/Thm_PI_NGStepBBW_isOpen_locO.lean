-- Prove2me | Theorems.hex_34.hex_9f.Thm_PI_NGStepBBW_isOpen_locO
-- name    : PI.NGStepBBW.isOpen_locO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:50.522278+00:00
-- url     : https://prove2.me/theorems/349fa8e4-a1b8-5add-858e-dd1a51015c56
-- title:
--   NGStep BBW: is Open loc O
-- statement:
--   The NGStep BBW construction uses the is Open loc O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/IsOpenLocO.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/IsOpenLocO.lean#L11-L50

import Definitions.hex_05.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_LatticeStabilizerFixed
import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc

theorem PI.NGStepBBW.isOpen_locO {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
    (L : LocE F E) : IsOpen (L.O : Set E) := by sorry
