-- Prove2me | solution 1 for GlobalTheory.PrinTwo.continuous_nU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:26.497802+00:00
-- url     : https://prove2.me/submissions/a157323f-7121-4446-a887-443d05f1c9ee

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstant
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_PrinTwo_nU_inv
import Theorems.hex_37.hex_31.Thm_GlobalTheory_PrinTwo_continuous_val_nU
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Topology
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution : Continuous (nU : k → GL (Fin (1 + 1)) k) := by
  refine Units.continuous_iff.2 ⟨continuous_val_nU, ?_⟩
  have h : (fun x : k => (((nU x : GL (Fin (1 + 1)) k)⁻¹ : GL (Fin (1 + 1)) k) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) k)) =
      fun x => ((nU (-x) : GL (Fin (1 + 1)) k) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) k) := by
    funext x; rw [nU_inv]
  rw [h]
  exact continuous_val_nU.comp continuous_neg
end GlobalTheory.PrinTwo
