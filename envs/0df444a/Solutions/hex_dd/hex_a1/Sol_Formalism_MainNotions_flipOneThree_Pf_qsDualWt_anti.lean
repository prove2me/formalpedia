-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.qsDualWt_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:19:07.309686+00:00
-- url     : https://prove2.me/submissions/d6610a6a-6df4-4e8e-be64-d9744fdc5d99

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {m : ℕ} (mu : Fin (m + 1) → ℤ) (h : Antitone mu) : Antitone (_root_.Formalism.MainNotions.flipOneThree.Pf.dualWt mu) := by
  intro i j hij
  exact neg_le_neg (h (Fin.rev_le_rev.mpr hij))
end Formalism.MainNotions.flipOneThree.Pf
