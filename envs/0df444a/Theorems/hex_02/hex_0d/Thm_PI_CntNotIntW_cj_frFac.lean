-- Prove2me | Theorems.hex_02.hex_0d.Thm_PI_CntNotIntW_cj_frFac
-- name    : PI.CntNotIntW.cj_frFac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:30.181167+00:00
-- url     : https://prove2.me/theorems/020da9c7-208e-5cbe-8ae3-3b66c6da07d2
-- title:
--   Cnt Not Int W: cj fr Fac
-- statement:
--   The Cnt Not Int W construction uses the cj fr Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseMulEquiv.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseMulEquiv.lean#L42-L47

import Mathlib
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.cj_frFac (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (a : Fin (D.R.rS + 1)) :
    (D.s.atP p).cj (frFac δ p a) = frFac δ p a := by sorry
