-- Prove2me | solution 1 for GlobalTheory.FockLowStab.atPl_fockAct2_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:25.331081+00:00
-- url     : https://prove2.me/submissions/2e4753f1-4421-4391-8f24-ef0c61283343

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationACompactIntegral
import Theorems.hex_47.hex_d3.Thm_GlobalTheory_FockLowStab_totalDegree_fockAct2_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_FockVac_atPl_tprod
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_KFixIrr_tprod_mem_degLE
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_TensIrr_atPl_tprod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.FockBridge
open scoped Classical
open GlobalTheory GlobalTheory.FockLowStab
open GlobalTheory.RealLift Formalism.BasicNotions.TH
namespace GlobalTheory.FockLowStab
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} (w : ι) {Y : Mat R S} (hY : IsKC Y) (k : ℕ)
    (T : ⨂[ℂ] _ : ι, Formalism.BasicNotions.TH.Pol P Q R S) (hT : T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S k) :
    atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (fockAct2 P Q R S Y) T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S k := by
  have hle : GlobalTheory.KFixIrr.degLE ι P Q R S k ≤ (GlobalTheory.KFixIrr.degLE ι P Q R S k).comap
      (atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w (fockAct2 P Q R S Y)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GlobalTheory.RealLift.atPl_tprod]
    refine GlobalTheory.KFixIrr.tprod_mem_degLE _ ?_
    have e1 : ∑ v, (Function.update f w (fockAct2 P Q R S Y (f w)) v).totalDegree =
        ∑ v, Function.update (fun v => (f v).totalDegree) w (fockAct2 P Q R S Y (f w)).totalDegree v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      exact Function.apply_update (fun _ p => MvPolynomial.totalDegree p) f w _ v
    rw [e1, Finset.sum_update_of_mem (Finset.mem_univ w)]
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ w)] at hf
    have := totalDegree_fockAct2_le hY (f w)
    omega
  exact hle hT
end GlobalTheory.FockLowStab
