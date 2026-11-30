-- Prove2me | solution 1 for GlobalTheory.TopMinorWedge.cmp_mulVec_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:01:47.562433+00:00
-- url     : https://prove2.me/submissions/00f78ca7-2b31-4437-aa8f-86bcd55ddefe

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
import Theorems.hex_11.hex_0a.Thm_GlobalTheory_TopMinorWedge_det_mul_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.TopMinorWedge
namespace GlobalTheory.TopMinorWedge
theorem _root_.solution {n l : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (f : Fin l → Fin n → ℂ) :
    BranchingSupport.cmp l g *ᵥ BranchingSupport.wedge f = BranchingSupport.wedge (fun b => g *ᵥ f b) := by
  funext I
  have h := det_mul_sub (g.submatrix (I.1.orderEmbOfFin I.2) id) (Matrix.of fun c b => f b c)
  have h2 : BranchingSupport.wedge (fun b => g *ᵥ f b) I =
      (g.submatrix (I.1.orderEmbOfFin I.2) id * (Matrix.of fun c b => f b c)).det := rfl
  rw [h2, h]
  rfl
end GlobalTheory.TopMinorWedge
