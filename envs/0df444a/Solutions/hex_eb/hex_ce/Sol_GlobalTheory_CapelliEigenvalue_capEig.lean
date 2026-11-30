-- Prove2me | solution 1 for GlobalTheory.CapelliEigenvalue.capEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:37.181501+00:00
-- url     : https://prove2.me/submissions/5bca04f4-44db-4588-96d3-34e04f61a169

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_ee.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliTransportUnitaryConjStatement
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerivedStatement
import Definitions.hex_c1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorUnitaryGroupLocalStatement
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliEigenvalueKFiniteDiscreteSeriesCoeff
import Theorems.hex_fa.hex_06.Thm_GlobalTheory_CapelliEigenvalue_coefSm_of
import Theorems.hex_50.hex_9a.Thm_GlobalTheory_CapelliEigenvalue_capEig_of_coefSm
import Theorems.hex_07.hex_66.Thm_GlobalTheory_T_capelli_operator_on_unitary_coefficient_eq_derived
import Theorems.hex_8c.hex_0d.Thm_GlobalTheory_T_capelli_operator_unitaryGroup_local
import Theorems.hex_b6.hex_03.Thm_GlobalTheory_T_capelli_transport_unitary_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PI.UpqRep
open GlobalTheory GlobalTheory.CapelliEigenvalue
open PI.UnitaryGroupMassFormula.CapelliEig
namespace GlobalTheory.CapelliEigenvalue
theorem _root_.solution (hK : PI.KFinSmooth) (hD : PI.DSInfCharCap.DSInfCharCap) : PI.CapelliEig.CapEig := by
  have hCoef : CoefSm := coefSm_of GlobalTheory.T.capelli_transport_unitary_conj GlobalTheory.T.capelli_operator_on_unitary_coefficient_eq_derived hD
  exact capEig_of_coefSm GlobalTheory.T.capelli_operator_unitaryGroup_local hCoef hK
end GlobalTheory.CapelliEigenvalue
