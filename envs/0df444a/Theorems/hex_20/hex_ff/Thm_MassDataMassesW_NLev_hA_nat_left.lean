-- Prove2me | Theorems.hex_20.hex_ff.Thm_MassDataMassesW_NLev_hA_nat_left
-- name    : MassDataMassesW.NLev.hA_nat_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:11:34.379061+00:00
-- url     : https://prove2.me/theorems/20ff1745-7d52-5fd2-97dc-7fd0ae8b4452
-- title:
--   NLev: h A nat left
-- statement:
--   The NLev construction uses the h A nat left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/SigROneTmul.lean#L41-L43

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)

theorem MassDataMassesW.NLev.hA_nat_left (y z : VA I) (c : ℕ) :
    hA I ((c : I.E ⊗[I.F] Af I.F) • y) z = (c : I.E ⊗[I.F] Af I.F) * hA I y z := by sorry
