-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.jdel_piF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:52:29.857717+00:00
-- url     : https://prove2.me/submissions/83367782-0154-4278-8e4d-00b9bb8da0a0

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_bc.hex_c7.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_piF_mono
import Theorems.hex_4c.hex_f9.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_jLat_piF_one
import Theorems.hex_b4.hex_df.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_det_diagC
import Theorems.hex_22.hex_83.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_map_diag_piF
import Theorems.hex_b3.hex_99.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_relIndex_piF
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_04.hex_e0.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_Lat_map
import Theorems.hex_b3.hex_84.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_map
import Theorems.hex_ea.hex_c6.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_del_nested
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
variable {E : Type} [Field E] [NumberField E] {e : ℕ}
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution {J : Fin e → FractionalIdeal (𝓞 E)⁰ E} (hJ : j_Lat (piF J)) :
    j_del (piF J) = (∏ j, FractionalIdeal.absNorm (J j)) *
      j_del (piF (fun _ : Fin e => (1 : FractionalIdeal (𝓞 E)⁰ E))) := by
  set a : Fin e → E := fun j => algebraMap (𝓞 E) E ((J j).den : 𝓞 E) with ha
  set C := diagC a fun j => den_ne (J j)
  have hm := map_diag_piF J
  have hK : j_Lat (piF (fun j => (((J j).num : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E))) := by
    rw [← hm]; exact j_Lat_map hJ C
  have e1 := j_del_map hJ C
  rw [hm, det_diagC] at e1
  have e2 := j_del_nested jLat_piF_one hK (piF_mono fun _ => FractionalIdeal.coeIdeal_le_one)
  rw [relIndex_piF, e1] at e2
  have hN : ∀ j, FractionalIdeal.absNorm (J j) = (Ideal.absNorm (J j).num : ℚ) / |Algebra.norm ℚ (a j)| := by
    intro j
    rw [FractionalIdeal.absNorm_eq, ha]
    congr 1
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  have hpos : ∀ j, 0 < |Algebra.norm ℚ (a j)| := fun j =>
    abs_pos.2 (Algebra.norm_ne_zero_iff.2 (den_ne (J j)))
  rw [map_prod, Finset.abs_prod] at e2
  push_cast at e2
  simp_rw [hN]
  rw [Finset.prod_div_distrib]
  have hP : 0 < ∏ j, |Algebra.norm ℚ (a j)| := Finset.prod_pos fun j _ => hpos j
  rw [div_mul_eq_mul_div, eq_div_iff hP.ne']
  linear_combination e2
end Formalism.L2.SG.Pf.LoopBGenIdx
