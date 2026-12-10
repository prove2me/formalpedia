-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.IsMH.C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:13.079022+00:00
-- url     : https://prove2.me/submissions/29ddb4e5-6a8f-4220-883a-6aa5a729751c

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_a9.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_zero
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
namespace IsMH
theorem _root_.solution (c : A) : IsMH (MvPolynomial.C c : MvPolynomial (ι × Fin n) A) (fun _ => 0) := by
  rw [MvPolynomial.C_apply]
  exact (IsMH.monomial 0 c).congr fun i => multideg_zero i
end IsMH
end Formalism.MainNotions.Proposition5Numerics
