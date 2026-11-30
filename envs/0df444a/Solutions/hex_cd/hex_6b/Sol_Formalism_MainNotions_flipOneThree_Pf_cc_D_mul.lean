-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_D_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:13:11.879143+00:00
-- url     : https://prove2.me/submissions/41754eb0-16f9-4862-867e-ba2f768e474f

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Type*} [Field K] (k : ℕ) (c : K) : lb_D k 1 c * lb_D k 1 c = lb_D k 1 (c * c) := by
  unfold lb_D
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs
  · rw [mul_inv]
  · rw [mul_one]
end Formalism.MainNotions.flipOneThree.Pf
