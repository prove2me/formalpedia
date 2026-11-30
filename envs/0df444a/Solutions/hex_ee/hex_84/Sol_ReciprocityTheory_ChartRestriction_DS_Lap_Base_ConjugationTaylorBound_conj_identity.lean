-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.conj_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T14:32:49.909389+00:00
-- url     : https://prove2.me/submissions/1b859553-311c-49b9-83b8-28f70f3bde47

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
open scoped Nat
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
theorem _root_.solution (a b u M : 𝔸) :
    a * M * b - M - (u * M - M * u) =
      M * (b - 1 + u) - u * M * u + u * M * (b - 1 + u) + (a - 1 - u) * M -
        (a - 1 - u) * M * u + (a - 1 - u) * M * (b - 1 + u) := by
  noncomm_ring
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
