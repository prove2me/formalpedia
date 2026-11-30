-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_par_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:03.991891+00:00
-- url     : https://prove2.me/submissions/86c711af-7446-47f6-8a31-4ae86e0b3eec

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hev : Even n') (s : Fin n') (d : ℕ) : IsOddPos (posSub s (2 * d)) ↔ IsOddPos s := by
  show (s.val + n' * (2 * d) - 2 * d) % n' % 2 = 1 ↔ s.val % 2 = 1
  rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hev)]
  have h2 : 2 * d ≤ n' * (2 * d) := Nat.le_mul_of_pos_left _ s.pos
  have h3 : n' * (2 * d) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right 2 d) n')
  generalize n' * (2 * d) = m at h2 h3
  omega
end Formalism.MainNotions.FormalGroupSystem.Pf
