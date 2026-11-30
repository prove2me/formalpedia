-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.DF.sq_norm_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:22:13.650522+00:00
-- url     : https://prove2.me/submissions/95d08e4a-8ee8-4f96-8b20-39719e50bfd5

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_5e.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestExtra
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_16.hex_14.Thm_UpperTheory_Reformulated_B_Yhb3_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.DF
theorem _root_.solution (x : Fin m → Fin n → ℂ) : ‖x‖ ^ 2 ≤ ∑ a, ∑ j, ‖x a j‖ ^ 2 :=
  _root_.UpperTheory.Reformulated.B.Yhb3.main x
end PositivityTheory.Rg.Sw.AbsSt.DF
