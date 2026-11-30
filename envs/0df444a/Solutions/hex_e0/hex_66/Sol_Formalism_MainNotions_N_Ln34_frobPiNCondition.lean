-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobPiNCondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:33:12.876618+00:00
-- url     : https://prove2.me/submissions/7919ed91-059d-4196-b434-cbe22207d3d5

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Theorems.hex_59.hex_19.Thm_Formalism_MainNotions_N_Ln34_frobenius_uniformiser_wach
import Theorems.hex_57.hex_f9.Thm_Formalism_MainNotions_N_Ln34_frobpin_sK_pos
import Theorems.hex_df.hex_8e.Thm_Formalism_MainNotions_N_Ln34_frobpin_sM
import Theorems.hex_76.hex_77.Thm_Formalism_MainNotions_LiftingTheory_hstr_CompleteB
import Theorems.hex_16.hex_44.Thm_Formalism_MainNotions_LiftingTheory_hstr_ps_D
import Theorems.hex_54.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_neZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : FrobPiNStep := by
  intro D HW F Cm CA CB CK hA l _ hl K LL hG π' E hp9 T h' hh' hc hj
  have hT1 := hA.1 l K 1 LL hG
  have hfree : Formalism.MainNotions.DeltaInvariantLattices.wachFree ((HW l).W K 1 LL hG) T := hT1.1 T hc
  have := Formalism.MainNotions.LiftingTheory.liftb_neZero ((HW l).W K 1 LL hG)
  have := Formalism.MainNotions.LiftingTheory.hstr_ps_D D HW F l K LL
  obtain ⟨I, hQI, hφI, hI⟩ := Formalism.MainNotions.LiftingTheory.hstr_CompleteB ((HW l).W K 1 LL hG) T hfree
  exact frobenius_uniformiser_wach _ T I hI hQI hφI ((HW l).W_s K 1 LL hG) hfree.1 h'
    (hT1.2.2.2.2.1 T (fun _ => h') (fun _ => h') hc (fun τ _ _ => hj τ)).1 _ _ _ π' E hp9
    (frobpin_sM K h' hh' (frobpin_sK_pos hl K LL hG))
end Formalism.MainNotions.N.Ln34
