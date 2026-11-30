-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.ex_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:46.643867+00:00
-- url     : https://prove2.me/submissions/4f11be1f-c8ab-4916-819d-1054fa9a3849

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {f g : TT → ℕ} (h : ∀ s, f s ≤ g s) (s : Fin n') :
    ex f s ≤ ex g s := by
  unfold ex
  split_ifs
  · exact h _
  · exact le_rfl
end Formalism.MainNotions.flipOneThree.Pf
