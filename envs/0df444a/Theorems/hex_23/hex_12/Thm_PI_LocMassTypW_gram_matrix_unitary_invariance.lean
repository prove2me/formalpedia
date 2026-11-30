-- Prove2me | Theorems.hex_23.hex_12.Thm_PI_LocMassTypW_gram_matrix_unitary_invariance
-- name    : PI.LocMassTypW.gram_matrix_unitary_invariance
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:46:05.146513+00:00
-- url     : https://prove2.me/theorems/23128bbd-4cc1-56f6-b268-9e8f482e9bd1
-- title:
--   Loc Mass Typ W: gram matrix unitary invariance
-- statement:
--   The Loc Mass Typ W construction uses the gram matrix unitary invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L92-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/HermitianFormStandardFrameVanishes.lean#L92-L133

import Definitions.hex_57.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WField
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix WGramP
open scoped TensorProduct

theorem PI.LocMassTypW.gram_matrix_unitary_invariance : GramU := by sorry
