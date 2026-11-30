-- Prove2me | solution 1 for PositivityTheory.RgBcC.Lpi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:29:07.95079+00:00
-- url     : https://prove2.me/submissions/76e1fee8-7150-427b-8825-89bcba640835

import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
import Definitions.hex_5e.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_DerTop
import Theorems.hex_9a.hex_ba.Thm_PositivityTheory_RgBcC_CxbDer_Lpi_apply
import Theorems.hex_9e.hex_6a.Thm_PositivityTheory_RgBcC_CxbDer_matL_Dop
import Theorems.hex_22.hex_4e.Thm_PositivityTheory_RgBcC_CxbDer_matL_Dop_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.CxbDer
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgBcC
theorem _root_.solution {n : ℕ} (B : Matrix (Md n) (Md n) ℂ) :
    (Lpi n B : Finset (Md n) → Finset (Md n) → ℂ) = ∑ r, ∑ s, B r s • (creL n (Pi.single r 1) * annL n (Pi.single s 1)) := by
  exact (funext fun B' => funext fun A => Lpi_apply B B' A).trans ((matL_Dop B).symm.trans (matL_Dop_sum B))
end PositivityTheory.RgBcC
