-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.alg_int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:08:08.420975+00:00
-- url     : https://prove2.me/submissions/14fb4a72-2f8e-4606-8b9c-e172ff1a8166

import Mathlib
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
import Definitions.hex_cc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_DVIsDiffVal
import Definitions.hex_b7.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_IotaAlgInj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_15.hex_8b.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_one_mem_oev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution (v : PlX X) (c : Fv X.B.I.F v) (hc : Valued.v c ≤ 1) :
    algebraMap (Fv X.B.I.F v) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) c ∈ OEv (E := X.B.I.E) v := by
  have e : algebraMap (Fv X.B.I.F v) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) c =
      (⟨c, hc⟩ : v.adicCompletionIntegers X.B.I.F) • (1 : Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [e]; exact Submodule.smul_mem _ _ (one_mem_oev v)
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
