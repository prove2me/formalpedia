-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.irrAt_of_rowTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:57.487483+00:00
-- url     : https://prove2.me/submissions/ce229756-baef-4205-881a-9d5f7995d2db

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} [Fintype I]
    {C : ColObj K I} {R : RowArg C} {x ε : ℝ} (h : FamColC.RowTr C R x ε) : IrrAt R x ε := h.irr
end Formalism.L2.GlobalTheoryTheory.ConcN
