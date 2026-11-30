-- Prove2me | Theorems.hex_23.hex_c5.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_mmPseudo_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.mmPseudo_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:37.371287+00:00
-- url     : https://prove2.me/theorems/23c5a059-68e8-5ae0-ba47-f1e683c8f7d8
-- title:
--   R6: mm Pseudo of
-- statement:
--   The R6 construction uses the mm Pseudo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentIdealPowersEqInv.lean#L238-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentIdealPowersEqInv.lean#L238-L253

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.mmPseudo_of (hg : GDiffPrime) : MMPseudo := by sorry
