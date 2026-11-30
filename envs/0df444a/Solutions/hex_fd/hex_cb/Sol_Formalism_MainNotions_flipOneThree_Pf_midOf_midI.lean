-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.midOf_midI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:11.428862+00:00
-- url     : https://prove2.me/submissions/ff7a53f6-742f-486c-b314-75c815cb18cb

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_38.hex_0b.Thm_Formalism_MainNotions_flipOneThree_Pf_midI_val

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
theorem _root_.solution (r : ℕ) (j : Fin r) : midOf (midI r j) = some j := by
  have hv := midI_val r j
  have h2 := j.isLt
  unfold midOf
  split_ifs with h
  · exact Option.some_inj.mpr (Fin.ext (by show (midI r j).val - 1 = j.val; omega))
  · exact absurd ⟨by omega, by omega⟩ h
end Formalism.MainNotions.flipOneThree.Pf
