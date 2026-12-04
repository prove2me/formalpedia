-- Prove2me | solution 1 for GlobalTheory.EulerTwU.thU_thU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:17:53.785259+00:00
-- url     : https://prove2.me/submissions/9fd74f63-29b3-4d60-9e06-83b42712e170

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Theorems.hex_bd.hex_53.Thm_GlobalTheory_EulerTwU_pc_prjG
import Theorems.hex_7e.hex_d1.Thm_GlobalTheory_EulerTwU_gl_ext
import Theorems.hex_83.hex_24.Thm_GlobalTheory_EulerTwU_cPl_mem_orb
import Theorems.hex_56.hex_05.Thm_GlobalTheory_EulerTwU_pc_gam
import Theorems.hex_0a.hex_1b.Thm_GlobalTheory_EulerTwU_pc_thF
import Theorems.hex_25.hex_75.Thm_GlobalTheory_EulerTwU_thF_thF
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
import Theorems.hex_81.hex_49.Thm_GlobalTheory_CuspRep_LocUniq_gl_ext
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwU
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwU
theorem _root_.solution (u : Pl E) (y : Gam E n u) : thU E n u (thU E n u y) = y := by
  apply Subtype.ext
  apply gl_ext
  intro v
  by_cases hv : v ∈ orb E u
  · change GeneralLinearGroup.map (pLoc E v) (prjG E n (orb E u) (thF E n (prjG E n (orb E u) (thF E n y.1)))) = _
    rw [pc_prjG, if_pos hv, pc_thF, pc_prjG, if_pos (cPl_mem_orb hv), ← pc_thF, thF_thF]
  · rw [pc_gam _ hv, pc_gam _ hv]
end GlobalTheory.EulerTwU
