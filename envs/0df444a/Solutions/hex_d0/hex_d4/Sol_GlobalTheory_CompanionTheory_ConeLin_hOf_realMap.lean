-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLin.hOf_realMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:44.964874+00:00
-- url     : https://prove2.me/submissions/71d3a4f8-7da9-4ff0-aef9-9b304634cfd3

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_fc.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminant
import Theorems.hex_f3.hex_e8.Thm_GlobalTheory_CompanionTheory_ConeLin_hOf_herm
import Theorems.hex_8d.hex_90.Thm_GlobalTheory_CompanionTheory_ConeLin_hOf_re
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_CompanionTheory_ConeLin_conj_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLin
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.ConeLin
theorem _root_.solution (g : Mat n) (v : Fin n × Fin n → ℝ) : hOf (realMap g v) = g * hOf v * gᴴ :=
  hOf_re _ (conj_herm g _ (hOf_herm v))
end GlobalTheory.CompanionTheory.ConeLin
