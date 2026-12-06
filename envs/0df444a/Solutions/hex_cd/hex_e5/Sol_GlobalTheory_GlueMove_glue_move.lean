-- Prove2me | solution 1 for GlobalTheory.GlueMove.glue_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:02.971363+00:00
-- url     : https://prove2.me/submissions/bb725097-5288-48a6-8efe-231dfe4f76d0

import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_c4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlueUnimodularLatticeRepsMoveIsometryFrames
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_GlueMove_gmap_injective
import Theorems.hex_b2.hex_7f.Thm_GlobalTheory_GlueMove_card_stabFix_move
import Theorems.hex_94.hex_8c.Thm_GlobalTheory_GlueMove_isGlueReps_move
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_GlueMove_upair_move
import Theorems.hex_23.hex_d6.Thm_GlobalTheory_GlueMove_mmof_move
import Theorems.hex_6f.hex_58.Thm_Formalism_HermitianLattices_Ext_L3_gmap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GlueMove
open Formalism.L2.SG.Pf.Cnt
namespace GlobalTheory.GlueMove
theorem _root_.solution : ∀ (D : D7) (T T' : D.host.E) (F G : LFlag (VS D) D.R.rS T) (F' G' : LFlag (VS D) D.R.rS T') (n : GV D), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT → (∀ a, frame G a = n (frame F a)) → (∀ a, frame G' a = n (frame F' a)) → ∀ s : Finset (LV D), Glue F F' s → ∃ s' : Finset (LV D), Glue G G' s' ∧ glueSum G G' s' = glueSum F F' s := by
  intro D T T' F G F' G' n hn hG hG' s hs
  refine ⟨s.image (Formalism.HermitianLatticesTheory.gmap n), ?_, ?_⟩
  · unfold GlobalTheory.GenMass.Glue at hs ⊢
    rw [upair_move F G F' G' n hG hG', mmof_move F G F' G' n hG hG']
    exact isGlueReps_move _ n hn _ _ _ hs
  · unfold GlobalTheory.GenMass.glueSum
    rw [Finset.sum_image (fun x _ y _ hxy => gmap_injective n hxy)]
    refine Finset.sum_congr rfl fun Λ _ => ?_
    rw [upair_move F G F' G' n hG hG', card_stabFix_move _ n hn]
end GlobalTheory.GlueMove
