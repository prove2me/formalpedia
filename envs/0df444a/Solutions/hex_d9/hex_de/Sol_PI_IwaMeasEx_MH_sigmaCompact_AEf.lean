-- Prove2me | solution 1 for PI.IwaMeasEx.MH.sigmaCompact_AEf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:16:15.908346+00:00
-- url     : https://prove2.me/submissions/db824842-08da-4528-a7b5-7c282d9ff835

import Definitions.hex_fa.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_CharEqOneOfPreimage
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_d8.hex_6c.Thm_PI_IwaMeasEx_AfT_isUnit_natCast
import Theorems.hex_34.hex_4c.Thm_PI_IwaMeasEx_Nrm_isCompact_IntAf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MH
open MeasureTheory Measure Topology Set Filter
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf MFI.locallyCompact_AEf
namespace PI.IwaMeasEx.MH
theorem _root_.solution : SigmaCompactSpace (AEf I) := by
  refine ⟨⟨fun N => (fun x => (((AfT.isUnit_natCast I (N + 1) (by omega)).unit⁻¹ : (AEf I)ˣ) : AEf I) * x) ''
    ((IntAf I.F I.E : Subring (AEf I)) : Set (AEf I)), fun N => (Nrm.isCompact_IntAf I).image
      (continuous_const.mul continuous_id), ?_⟩⟩
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨N, hN, hmem⟩ := AfT.exists_nat_mul_mem I t
  refine Set.mem_iUnion.2 ⟨N - 1, (N : AEf I) * t, hmem, ?_⟩
  have e : ((N - 1 + 1 : ℕ) : AEf I) = N := by congr 1; omega
  show (((AfT.isUnit_natCast I (N - 1 + 1) (by omega)).unit⁻¹ : (AEf I)ˣ) : AEf I) * ((N : AEf I) * t) = t
  rw [← mul_assoc]
  have h2 : (((AfT.isUnit_natCast I (N - 1 + 1) (by omega)).unit⁻¹ : (AEf I)ˣ) : AEf I) * (N : AEf I) = 1 := by
    rw [← e]; exact (AfT.isUnit_natCast I (N - 1 + 1) (by omega)).val_inv_mul
  rw [h2, one_mul]
end PI.IwaMeasEx.MH
