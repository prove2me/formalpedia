-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E2.secs_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:08:45.763736+00:00
-- url     : https://prove2.me/submissions/d690c64f-5dd1-4c59-b07c-77e53938815b

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E2
theorem _root_.solution {ts ts' : List (Deg k × R)} (hp : ts.Perm ts') : secs ts = secs ts' := by
  unfold secs
  congr 1
  ext s
  show (∃ d, (d, s) ∈ ts) ↔ (∃ d, (d, s) ∈ ts')
  simp only [hp.mem_iff]
end Formalism.MainNotions.V.Pf.V2.Calc.E2
