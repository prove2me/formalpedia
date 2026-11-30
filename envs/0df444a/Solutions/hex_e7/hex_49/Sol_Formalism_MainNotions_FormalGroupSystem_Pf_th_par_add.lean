-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_par_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:59:57.62138+00:00
-- url     : https://prove2.me/submissions/8018cbde-ad4e-4bb5-bf86-758b5d20c61c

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
theorem _root_.solution (hev : Even n') (s : Fin n') (d : ℕ) : IsOddPos (posAdd s (2 * d)) ↔ IsOddPos s := by
  show (s.val + 2 * d) % n' % 2 = 1 ↔ s.val % 2 = 1
  rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hev)]
  omega
end Formalism.MainNotions.FormalGroupSystem.Pf
