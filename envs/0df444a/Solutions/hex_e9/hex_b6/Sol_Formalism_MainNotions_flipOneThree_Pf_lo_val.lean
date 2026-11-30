-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lo_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:15:05.153498+00:00
-- url     : https://prove2.me/submissions/8b8470e1-1003-4bb6-ab5f-9a3ea6b06a83

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral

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
theorem _root_.solution (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
    (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl)) (i : Fin (mm + 1 + 1)) :
    (lam - wtPQ (mm + 1) P Q) i = if i = 0 then (ccl : ℤ) else if i = Fin.last (mm + 1) then -(ccl : ℤ) else lam i := by
  rw [Pi.sub_apply]
  unfold wtPQ
  split_ifs with h1 h2
  · rw [h1, h0]; ring
  · rw [h2, hl]; ring
  · ring
end Formalism.MainNotions.flipOneThree.Pf
