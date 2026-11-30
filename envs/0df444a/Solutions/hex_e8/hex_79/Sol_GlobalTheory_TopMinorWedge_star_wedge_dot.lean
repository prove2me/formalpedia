-- Prove2me | solution 1 for GlobalTheory.TopMinorWedge.star_wedge_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:02:01.872965+00:00
-- url     : https://prove2.me/submissions/621a7eeb-091c-49f6-8884-542ca03ddb53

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
theorem _root_.solution {n l : ℕ} (f f' : Fin l → Fin n → ℂ) :
    star (BranchingSupport.wedge f) ⬝ᵥ BranchingSupport.wedge f' = (Matrix.of fun a b => star (f a) ⬝ᵥ f' b).det := by
  have h := det_mul_sub (Matrix.of fun a c => star (f a c)) (Matrix.of fun c b => f' b c)
  have h2 : (Matrix.of fun a b => star (f a) ⬝ᵥ f' b) =
      (Matrix.of fun a c => star (f a c)) * (Matrix.of fun c b => f' b c) := rfl
  rw [h2, h]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [Pi.star_apply, BranchingSupport.wedge, ← Matrix.det_conjTranspose]
  rfl
end GlobalTheory.TopMinorWedge
