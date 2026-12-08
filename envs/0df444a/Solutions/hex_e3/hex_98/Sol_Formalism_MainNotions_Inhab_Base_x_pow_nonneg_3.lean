-- Prove2me | solution 3 for Formalism.MainNotions.Inhab.Base.x_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:00:49.822582+00:00
-- url     : https://prove2.me/submissions/f2dc2fb5-59a5-40a2-b450-2b428bd2aee1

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
open Formalism.MainNotions.Inhab.Base
theorem solution (hx : 0 ≤ x) : 0 ≤ x ^ (eps / 5) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold eps; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
