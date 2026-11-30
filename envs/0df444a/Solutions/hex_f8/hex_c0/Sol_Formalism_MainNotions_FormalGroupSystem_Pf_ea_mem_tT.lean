-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_mem_tT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:40.153538+00:00
-- url     : https://prove2.me/submissions/731a0799-a2ad-4a44-b6dd-63f54606aed3

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss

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
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : ZMod (2 * ν)) : s ∈ ea_tT hn TT ↔ (ea_eS hn).symm s ∈ TT := by
  unfold ea_tT
  rw [Finset.mem_map_equiv]
end Formalism.MainNotions.FormalGroupSystem.Pf
