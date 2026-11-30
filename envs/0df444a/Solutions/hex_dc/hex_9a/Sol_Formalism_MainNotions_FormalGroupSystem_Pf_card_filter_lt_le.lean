-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.card_filter_lt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:56:36.620267+00:00
-- url     : https://prove2.me/submissions/9f4bcfb7-9f44-45b5-b75c-efea8b45f7ef

import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges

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
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (N i : ℕ) : (univ.filter fun x : Fin N => x.val < i).card ≤ i := by
  have := Finset.card_le_card_of_injOn (s := univ.filter fun x : Fin N => x.val < i) (t := range i)
    (fun x => x.val) (fun x hx => by
      have hx' := (mem_filter.1 (Finset.mem_coe.1 hx)).2
      exact Finset.mem_coe.2 (mem_range.2 hx')) (fun x _ y _ hxy => Fin.ext hxy)
  rwa [card_range] at this
end Formalism.MainNotions.FormalGroupSystem.Pf
