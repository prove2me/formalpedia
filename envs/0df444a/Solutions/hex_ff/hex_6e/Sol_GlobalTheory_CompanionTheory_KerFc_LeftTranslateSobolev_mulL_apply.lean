-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.mulL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:28:45.563972+00:00
-- url     : https://prove2.me/submissions/61b75b1b-7ce2-4e88-9c33-2605704d00e8

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_8d.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
theorem _root_.solution (a y : Mat n) : mulL a y = a * y := rfl
end GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
