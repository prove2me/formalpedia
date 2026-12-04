-- Prove2me | solution 1 for GlobalTheory.KeyRel.tri_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:12.27838+00:00
-- url     : https://prove2.me/submissions/b7f7f4cf-dbd4-48e2-8425-08b5326997c0

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_a9.hex_95.Thm_GlobalTheory_KeyRel_xflag_mono
import Theorems.hex_18.hex_92.Thm_GlobalTheory_KeyRel_e_mem_xflag
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_KeyRel_frame_cs
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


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
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}
namespace GlobalTheory.KeyRel
theorem _root_.solution {T T' : D.host.E} (P : LFlag (VS D) D.R.rS T) (Q : LFlag (VS D) D.R.rS T') (φ : GV D)
    (h : ∀ a : Fin (D.R.rS + 1), φ (frame P a) - frame Q a ∈ Xflag Q a.val) :
    ∀ j, (Xflag P j).map (φ : (VS D).V →ₗ[D.host.E] (VS D).V) ≤ Xflag Q j := by
  intro j
  show Submodule.map _ (Submodule.span _ _) ≤ _
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  have h1 := h i.castSucc
  rw [frame_cs, frame_cs] at h1
  have h2 : φ (P.fl.e i) = (φ (P.fl.e i) - Q.fl.e i) + Q.fl.e i := by abel
  show φ (P.fl.e i) ∈ _
  rw [h2]
  exact add_mem (xflag_mono Q (le_of_lt hi) h1) (e_mem_xflag Q i hi)
end GlobalTheory.KeyRel
