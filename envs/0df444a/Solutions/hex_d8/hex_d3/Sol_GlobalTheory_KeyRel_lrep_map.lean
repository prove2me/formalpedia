-- Prove2me | solution 1 for GlobalTheory.KeyRel.lrep_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:55.306652+00:00
-- url     : https://prove2.me/submissions/2a8633a8-3a89-4349-bb15-d9097a160688

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_1d.hex_78.Thm_GlobalTheory_KeyRel_orth_map
import Theorems.hex_e7.hex_33.Thm_Formalism_L2_SG_Pf_orth_map
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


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
theorem _root_.solution (K : GV D) (hK : K ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) {T T' : D.host.E}
    (P : LFlag (VS D) D.R.rS T) (Q : LFlag (VS D) D.R.rS T')
    (hPQ : (Xsp P).map (K : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp Q) (Λ : LV D) (y : (VS D).V) :
    K y ∈ Lrep (Formalism.HermitianLatticesTheory.gmap K Λ) Q ↔ y ∈ Lrep Λ P := by
  have hg : K y ∈ Formalism.HermitianLatticesTheory.gmap K Λ ↔ y ∈ Λ := by
    unfold Formalism.HermitianLatticesTheory.gmap
    constructor
    · intro H
      obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.1 H
      have : z = y := K.injective hzy
      exact this ▸ hz
    · intro H; exact Submodule.mem_map_of_mem H
  unfold Lrep
  rw [Submodule.mem_inf, Submodule.mem_inf, hg]
  show _ ∧ K y ∈ orth (VS D) (Xsp Q) ↔ _ ∧ y ∈ orth (VS D) (Xsp P)
  rw [← hPQ, orth_map K hK]
end GlobalTheory.KeyRel
