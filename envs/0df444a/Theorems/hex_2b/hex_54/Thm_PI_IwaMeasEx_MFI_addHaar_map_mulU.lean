-- Prove2me | Theorems.hex_2b.hex_54.Thm_PI_IwaMeasEx_MFI_addHaar_map_mulU
-- name    : PI.IwaMeasEx.MFI.addHaar_map_mulU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:11:00.802361+00:00
-- url     : https://prove2.me/theorems/2b5402d1-66ae-5f74-ab3b-6d6ca2816ad5
-- title:
--   MFI: add Haar map mul U
-- statement:
--   The MFI construction uses the add Haar map mul U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LocallyCompactAEf.lean#L39-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/LocallyCompactAEf.lean#L39-L70

import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_60.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RelIndexUH
import Definitions.hex_8e.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LeviSizesMeasurable
import Definitions.hex_bc.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_LocallyCompactAEf
import Theorems.hex_55.hex_44.Thm_PI_IwaMeasEx_MF_haar_map_eq_relIndex
import Theorems.hex_b7.hex_53.Thm_PI_IwaMeasEx_MF_measure_eq_relIndex_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MFI
open MeasureTheory Measure NumberField
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne PI.IwaMeasEx.Nrm
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf
attribute [local instance] locallyCompact_AEf

theorem PI.IwaMeasEx.MFI.addHaar_map_mulU (u : (AEf I)ˣ) (hu : (u : AEf I) ∈ IntAf I.F I.E) :
    (addHaar : Measure (AEf I)).map (mulU I u) = ENNReal.ofReal (nrmF I u)⁻¹ • addHaar := by sorry
