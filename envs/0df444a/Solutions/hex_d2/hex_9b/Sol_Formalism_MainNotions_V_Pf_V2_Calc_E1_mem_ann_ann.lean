-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.mem_ann_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:28.98368+00:00
-- url     : https://prove2.me/submissions/40169456-0492-463f-8778-2cb045a276a5

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (G : GMod B R k) : s ∈ (G.ann s d).Ann := by
  rw [GMod.Ann, Module.mem_annihilator]
  intro x
  exact Subtype.ext x.2
end Formalism.MainNotions.V.Pf.V2.Calc.E1
