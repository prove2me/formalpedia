-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRedLie.isClosed_unitsOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:16.722255+00:00
-- url     : https://prove2.me/submissions/405219b5-d715-4bc3-8964-e76153024fa4

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Definitions.hex_f1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieAlgebraOfExpLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedLie
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
namespace GlobalTheory.CompanionTheory.LinRedLie
theorem _root_.solution (hG : GlobalTheory.LinRed.IsLinRed G) :
    IsClosed (unitsOf hG : Set (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
  refine isClosed_of_closure_subset fun u hu => ?_
  refine hG.closed _ u.isUnit ?_
  exact closure_mono (fun v hv => hv) (map_mem_closure Units.continuous_val hu (fun v hv => hv))
end GlobalTheory.CompanionTheory.LinRedLie
