-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.exact_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:10:09.411507+00:00
-- url     : https://prove2.me/submissions/30bca857-d51e-4e3d-8540-46fcf766dc4a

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
theorem _root_.solution : Function.Exact (annMap S.f s d) (annMap S.g s d) := by
  intro x
  constructor
  · intro hx
    have hx' : S.g x.1 = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (S.exact _).1 hx'
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    show s • y = 0
    apply S.inj
    rw [map_smul, hy, map_zero]
    exact x.2
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((S.exact _).2 ⟨y.1, rfl⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E1
