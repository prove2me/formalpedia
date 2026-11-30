-- Prove2me | Theorems.hex_32.hex_3d.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_e_mem_xa
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.e_mem_xa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:25.519172+00:00
-- url     : https://prove2.me/theorems/323d8bd3-c447-594c-a45c-79044449c687
-- title:
--   In SRelevant W: e mem xa
-- statement:
--   The In SRelevant W construction uses the e mem xa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L18-L18

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.InSRelevantW.e_mem_xa {T : E} (G : FlagG S r T) (i : Fin r) : G.e i ∈ G.Xa (i.val + 1) := by sorry
