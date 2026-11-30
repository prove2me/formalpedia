-- Prove2me | Theorems.hex_14.hex_cc.Thm_PI_LocMassTypW_unipSplitF_of
-- name    : PI.LocMassTypW.unipSplitF_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:25.352707+00:00
-- url     : https://prove2.me/theorems/14cc002c-ca4f-5321-be19-4b3d664185b6
-- title:
--   Loc Mass Typ W: unip Split F of
-- statement:
--   The Loc Mass Typ W construction uses the unip Split F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WField.lean#L148-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/WField.lean#L148-L255

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_04.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_TransitiveOverLocalRings
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct

theorem PI.LocMassTypW.unipSplitF_of (hG : GramU) (hS : SplitR) (hLs : LatStd) : UnipSplitF := by sorry
