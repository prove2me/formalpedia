-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.exists_codeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:03.812135+00:00
-- url     : https://prove2.me/submissions/281fb117-fe00-4920-8327-627f94469887

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {W : Type} (code : Finset W) :
    ∃ (c : Fin code.card → W) (hc : Function.Injective c), codeOf c hc = code := by
  refine ⟨fun i => (code.equivFin.symm i).1, fun i j h => code.equivFin.symm.injective (Subtype.ext h), ?_⟩
  ext w
  refine ⟨fun h => ?_, fun h => Finset.mem_map.2 ⟨code.equivFin ⟨w, h⟩, Finset.mem_univ _, ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    rw [← hi]
    exact (code.equivFin.symm i).2
  · exact congrArg Subtype.val (code.equivFin.symm_apply_apply ⟨w, h⟩)
end GlobalTheory.ObjExCompare
