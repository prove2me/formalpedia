-- Prove2me | solution 1 for GlobalTheory.ReindexTorus.val_reindexGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:10.106091+00:00
-- url     : https://prove2.me/submissions/a7662c0f-fe73-4d79-92c5-5226bccb1651

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_0e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ReindexTorus
namespace GlobalTheory.ReindexTorus
theorem _root_.solution (k : Type) [Field k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (σ : n ≃ n') (g : GL n k) : (reindexGL k σ g).val = Matrix.reindex σ σ g.val := rfl
end GlobalTheory.ReindexTorus
