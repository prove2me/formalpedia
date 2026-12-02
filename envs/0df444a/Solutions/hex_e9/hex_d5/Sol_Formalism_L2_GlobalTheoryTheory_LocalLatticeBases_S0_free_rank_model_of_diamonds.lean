-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.free_rank_model_of_diamonds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:05:14.200548+00:00
-- url     : https://prove2.me/submissions/4c532a67-635d-4e44-8bb3-421deabc73bf

import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_52.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_8f.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CoordMapInjective
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_69.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_DiamondCommDistinctPlaces
import Definitions.hex_42.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalDiamondOfSplitIdempotent
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Theorems.hex_4d.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_forms_level_zero_linear_equiv
import Theorems.hex_0d.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_rep_mulSingle_eq_rho
import Theorems.hex_d7.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_zero_of_group_action_zero
import Theorems.hex_a8.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_acts_freely_classes
import Theorems.hex_c1.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_free_rank_model_of_free_action
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf) :
    Nonempty (FreeRankModel (D.mem u).A) := by
  haveI : Fact (D.mem u).A.T.Prime := ⟨(D.mem u).A.T_prime⟩
  obtain ⟨d, Φ, hΦ⟩ := forms_level_zero_linear_equiv Tf hS
  letI : MulAction ((D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) ((D.mem u).C.cls 0) :=
    MulAction.compHom _ (t2xAc Tf hE)
  refine free_rank_model_of_free_action (D.mem u).A (fun v => t2xU v) Φ (t2xRho Tf hE) ?_ ?_ ?_
  · intro g c φ h
    rw [hΦ] at h ⊢
    exact zero_of_group_action_zero Tf hE g c φ h
  · intro g c h
    exact group_acts_freely_classes Tf hS hE g c h
  · intro v a φ
    rw [group_rep_mulSingle_eq_rho, MulEquiv.symm_apply_apply]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
