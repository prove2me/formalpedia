-- Prove2me | Theorems.hex_17.hex_40.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_locS_idem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.locS_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:53:54.15686+00:00
-- url     : https://prove2.me/theorems/1740ad6b-2e68-5945-87eb-0e28f1f9953c
-- title:
--   R6: loc S idem
-- statement:
--   The R6 construction uses the loc S idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentIdealPowersEqInv.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DifferentIdealPowersEqInv.lean#L20-L27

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
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.locS_idem (S : Submonoid R) (L : Submodule R W) :
    Formalism.HermitianLatticesTheory.locS S (Formalism.HermitianLatticesTheory.locS S L) = Formalism.HermitianLatticesTheory.locS S L := by sorry
