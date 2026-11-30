-- Prove2me | Theorems.hex_10.hex_d2.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:32:49.511618+00:00
-- url     : https://prove2.me/theorems/10d2999e-c6a7-43d7-9f36-b360b3902eb9
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of   fdee0ebd336f: P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of   fdee0ebd336f
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of   fdee0ebd336f construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of   fdee0ebd336f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L309-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L309-L310

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f (h1 : GramNondeg) (h2 : AgreeOnH) (h3 : WAniso) (h5 : EigenvalueLastLineOne) :
    PI.BetaLUniq := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«betaLUniq_of''» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of___fdee0ebd336f
