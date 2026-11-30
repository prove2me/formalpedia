-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ColDictValCPf.highest_weight_vector_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:54:38.574499+00:00
-- url     : https://prove2.me/submissions/e637cae3-7c4b-40d2-8760-f8e79c9a0d17

import Mathlib
import Definitions.hex_d5.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CayleyIrreducibility_DivClosedOf
import Definitions.hex_ba.hex_ac.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWLine
import Definitions.hex_6e.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylLeDual
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_43.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_RowDivStable
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_d5.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CayleyIrreducibility_HighestWeightVectorUnique
import Theorems.hex_87.hex_12.Thm_Formalism_L2_SG_Pf_ColDictValCPf_eval_tenV
import Theorems.hex_16.hex_60.Thm_Formalism_L2_SG_Pf_ColDictValCPf_uniq_iter
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictValCPf
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.L2.SG.Pf.ColDictPf MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Formalism.L2.SG.Pf.ColDictValCPf
theorem _root_.solution : Uniq := by
  unfold Uniq
  intro ι _ _ n lam Q hQ hk
  refine ⟨eval (fun v : ι × Fin n × Fin n => idPoint ℂ n n v.2) Q, ?_⟩
  apply MvPolynomial.funext
  intro x
  rw [uniq_iter lam Q hQ hk Finset.univ x, MvPolynomial.smul_eval]
  simp only [tenHW, eval_tenV, Finset.mem_univ, if_true]
  ring
end Formalism.L2.SG.Pf.ColDictValCPf
