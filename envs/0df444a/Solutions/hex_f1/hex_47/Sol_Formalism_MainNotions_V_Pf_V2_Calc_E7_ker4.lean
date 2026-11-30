-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.ker4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:09:17.895647+00:00
-- url     : https://prove2.me/submissions/1340d8fc-b087-4924-bb79-a4690fbaa9f3

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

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
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution (y : ((F.shift d).quot s').M) :
    phi4 F s s' d y = 0 ↔ y ∈ LinearMap.range (phi3 F s s' d) := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (LinearMap.range (LinearMap.lsmul R F.M s')).mkQ_surjective y
    have h' : s • x ∈ LinearMap.range (LinearMap.lsmul R F.M (s * s')) :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨z, hz⟩ := h'
    have hz' : (s * s') • z = s • x := hz
    refine ⟨⟨x - s' • z, ?_⟩, ?_⟩
    · show s • (x - s' • z) = 0
      rw [smul_sub, ← mul_smul, hz', sub_self]
    · show (LinearMap.range (LinearMap.lsmul R F.M s')).mkQ (x - s' • z) = _
      rw [map_sub, sub_eq_self]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
  · rintro ⟨w, rfl⟩
    have hw : s • w.1 = 0 := w.2
    show (LinearMap.range (LinearMap.lsmul R F.M (s * s'))).mkQ (s • w.1) = 0
    rw [hw, map_zero]
end Formalism.MainNotions.V.Pf.V2.Calc.E7
