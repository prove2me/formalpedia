-- Prove2me | solution 1 for PI.SRW.ddS_cstab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:52.844245+00:00
-- url     : https://prove2.me/submissions/4a4775b8-1f60-4bde-86c9-e287a66c3235

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_34.hex_db.Thm_PI_CMT_coe_conj
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
open PI PI.SRW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.SRW
theorem _root_.solution (D : D7) : CStab (ddS D) := by
  have hfix : PI.CMT.conj.comp (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) =
      algebraMap (𝓞 D.host.F) (𝓞 D.host.E) := by
    ext a
    rw [RingHom.comp_apply, PI.CMT.coe_conj]
    refine (D.sp.cm.fixed _).2 ⟨(a : D.host.F), ?_⟩
    rfl
  intro x hx
  rw [ddS] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
  refine (FractionalIdeal.mem_coeIdeal _).mpr ⟨PI.CMT.conj y, ?_, PI.CMT.coe_conj y⟩
  rw [← hfix, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ hy
end PI.SRW
