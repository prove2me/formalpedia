-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:08.319607+00:00
-- url     : https://prove2.me/submissions/95dee0cf-e5df-487f-84c9-d21fafa900a2

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (h : T ∈ ex) (hc : Nat.Coprime T B.QS) :
    T ∈ (host2 B u0 ex).levelPrimes :=
  Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hc⟩)
end Formalism.MainNotions.Inhab
