-- Prove2me | solution 3 for GlobalTheory.adapt_map_flag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:18:55.947812+00:00
-- url     : https://prove2.me/submissions/a8b92cd4-8339-47dc-8e4e-657064e49968

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_d2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryMapFlagSpaces
import Theorems.hex_5a.hex_5d.Thm_GlobalTheory_Unfold_SideEq_map_xsp
import Theorems.hex_de.hex_ae.Thm_GlobalTheory_Unfold_SideEq_map_xflag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory
theorem _root_.solution (D : D7) (T : D.host.E) (F G : LFlag (VS D) D.R.rS T) (g : GV D) (hg : Adapt g F G) :
    (∀ j : ℕ, (Xflag F j).map (g : (VS D).V →ₗ[D.host.E] (VS D).V) = Xflag G j) ∧
      (Xsp F).map (g : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp G := by
  first
  | exact ⟨(fun j => (GlobalTheory.Unfold.SideEq.map_xflag hg j)), (GlobalTheory.Unfold.SideEq.map_xsp hg)⟩
  | (intros; exact ⟨(fun j => (GlobalTheory.Unfold.SideEq.map_xflag hg j)), (GlobalTheory.Unfold.SideEq.map_xsp hg)⟩)
  | (apply GlobalTheory.Unfold.SideEq.map_xflag <;> first | assumption | infer_instance)
