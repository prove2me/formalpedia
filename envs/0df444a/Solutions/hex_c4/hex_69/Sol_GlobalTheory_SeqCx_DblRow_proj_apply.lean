-- Prove2me | solution 1 for GlobalTheory.SeqCx.DblRow.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:41:29.990143+00:00
-- url     : https://prove2.me/submissions/c0bbcd66-a251-4bd3-8ddd-43ee3f0a7fda

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_aa.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqHorizontalCycleIsBoundaryOfSlicesExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open GlobalTheory GlobalTheory.SeqCx
open GlobalTheory.SeqCx.DblRow
variable {V W : Type}
namespace GlobalTheory.SeqCx.DblRow
theorem _root_.solution (w : List W) (x : List V × List W →₀ ℤ) (l : List V) :
    proj w x l = x (l, w) := rfl
end GlobalTheory.SeqCx.DblRow
