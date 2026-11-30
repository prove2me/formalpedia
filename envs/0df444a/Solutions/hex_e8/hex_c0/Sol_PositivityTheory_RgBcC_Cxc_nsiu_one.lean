-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxc.nsiu_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:52:47.925226+00:00
-- url     : https://prove2.me/submissions/cc4d325c-3412-4205-ac92-af5beb6b0611

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_bd.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_DetPowSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxc
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxc
theorem _root_.solution (h : IsUnit (1 : Mat n).det) : Matrix.nonsingInvUnit (1 : Mat n) h = 1 := Units.ext rfl
end PositivityTheory.RgBcC.Cxc
