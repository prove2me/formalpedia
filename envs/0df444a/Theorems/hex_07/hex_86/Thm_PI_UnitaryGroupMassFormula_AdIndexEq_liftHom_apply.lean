-- Prove2me | Theorems.hex_07.hex_86.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_liftHom_apply
-- name    : PI.UnitaryGroupMassFormula.AdIndexEq.liftHom_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:52:47.720745+00:00
-- url     : https://prove2.me/theorems/0786853d-05e4-4310-9cce-7f7ce488bacb
-- title:
--   Ad Index Eq: lift Hom apply
-- statement:
--   The Ad Index Eq construction uses the lift Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/Assemble.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdelicIndexEquality/Assemble.lean#L68-L69

import Definitions.hex_de.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_ModQOneOfClosure
import Definitions.hex_2c.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_ModQEqOneOfMemNormalizer
import Definitions.hex_e7.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst) (v : HeightOneSpectrum (𝓞 I.F))

theorem PI.UnitaryGroupMassFormula.AdIndexEq.liftHom_apply (hL : LiftU) (hJ : MatVInj) (g : Uv I v) :
    liftHom I v hL hJ g = liftFn I v hL g := by sorry
