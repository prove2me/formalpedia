-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.posOf_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:31.392269+00:00
-- url     : https://prove2.me/submissions/e6d1506b-eb26-4ed8-ad83-a577177ac585

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (n' : ℕ) [NeZero n'] (x : ℤ) : ((posOf n' x).val : ℤ) = x % (n' : ℤ) := by
  have h0 : 0 ≤ x % (n' : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (NeZero.ne n'))
  have h1 : x % (n' : ℤ) < n' := Int.emod_lt_of_pos _ (by exact_mod_cast NeZero.pos n')
  show (((x % (n' : ℤ)).toNat % n' : ℕ) : ℤ) = _
  generalize x % (n' : ℤ) = y at *
  have h2 := Int.toNat_of_nonneg h0
  have h3 : y.toNat < n' := by omega
  rw [Nat.mod_eq_of_lt h3, h2]
end Formalism.MainNotions.SelectionLemmas.Pf
