-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.dd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:21.824644+00:00
-- url     : https://prove2.me/submissions/7a4c70c4-b2b8-43bf-bd72-f3791fee9c85

import Mathlib
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
import Definitions.hex_cc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_DVIsDiffVal
import Definitions.hex_b7.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_IotaAlgInj
import Theorems.hex_5f.hex_19.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_pow_tr
import Theorems.hex_f5.hex_88.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_alg_int_mem
import Theorems.hex_9c.hex_f9.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_ddS_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_64.hex_db.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_dV_ne_zero
import Theorems.hex_8b.hex_4a.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_alg_alg
import Theorems.hex_dc.hex_38.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_val_pow_le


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
theorem _root_.solution (hT : OmVDdTr X) (v : PlX X) (k : ℕ) (x : D.host.E) (hx : x ∈ ddS D ^ k) :
    sc (E := X.B.I.E) v ((dV v)⁻¹ ^ k) * inclR (F := X.B.I.F) (Fv X.B.I.F v) (X.ιE.symm x) ∈ OEv (E := X.B.I.E) v := by
  rw [ddS_pow, FractionalIdeal.mem_coeIdeal] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hle : Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F) ^ k) ≤
      Qi X v ((dV v)⁻¹ ^ k) := by
    rw [Ideal.map_le_iff_le_comap]
    intro d hd
    obtain ⟨x, hx, ex⟩ := pow_tr X hT k d hd
    show sc (E := X.B.I.E) v ((dV v)⁻¹ ^ k) * inclR (F := X.B.I.F) (Fv X.B.I.F v)
      (X.ιE.symm ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) d : 𝓞 D.host.E) : D.host.E)) ∈ OEv (E := X.B.I.E) v
    have e1 : ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) d : 𝓞 D.host.E) : D.host.E) = ((d : D.host.F) : D.host.E) := rfl
    rw [e1, ← ex, RingEquiv.symm_apply_apply, ← alg_alg]
    change algebraMap (Fv X.B.I.F v) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) _ * _ ∈ _
    rw [← map_mul]
    refine alg_int_mem X v _ ?_
    rw [map_mul]
    show Valued.v ((dV v)⁻¹ ^ k) * Valued.v (algebraMap X.B.I.F (Fv X.B.I.F v) (x : X.B.I.F)) ≤ 1
    rw [map_pow, map_inv₀]
    have h1 := val_pow_le v k x hx
    have h0 : Valued.v (dV v) ≠ 0 := (Valuation.ne_zero_iff _).2 (dV_ne_zero v)
    calc (Valued.v (dV v))⁻¹ ^ k * Valued.v (algebraMap X.B.I.F (Fv X.B.I.F v) (x : X.B.I.F))
        ≤ (Valued.v (dV v))⁻¹ ^ k * Valued.v (dV v) ^ k := mul_le_mul' le_rfl h1
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  exact hle hi
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
