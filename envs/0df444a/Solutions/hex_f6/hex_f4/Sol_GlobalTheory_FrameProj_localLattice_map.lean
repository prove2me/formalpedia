-- Prove2me | solution 1 for GlobalTheory.FrameProj.localLattice_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:25:00.008387+00:00
-- url     : https://prove2.me/submissions/e8d92fdc-acb6-4a43-98d8-dcb2c5732bab

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open GlobalTheory GlobalTheory.FrameProj
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace GlobalTheory.FrameProj
theorem _root_.solution (f : (VS D).V →ₗ[D.host.E] (VS D).V) (fp : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p)
    (hf : ∀ x, baseChange₂ D p (f x) = fp (baseChange₂ D p x)) (Λ : LV D) :
    lattice₂ D Z.M p (Λ.map (f.restrictScalars (𝓞 D.host.E))) =
      (lattice₂ D Z.M p Λ).map (fp.restrictScalars (Z.M p).L.O) := by
  unfold lattice₂
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  refine Set.image_congr fun x _ => ?_
  exact hf x
end GlobalTheory.FrameProj
