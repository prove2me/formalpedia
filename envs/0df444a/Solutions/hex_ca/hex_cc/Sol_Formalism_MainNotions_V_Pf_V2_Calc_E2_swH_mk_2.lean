-- Prove2me | solution 2 for Formalism.MainNotions.V.Pf.V2.Calc.E2.swH_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:59.722418+00:00
-- url     : https://prove2.me/submissions/8f4eb80a-f3fc-483b-9d4b-693078011615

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
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (s t : R)
open LinearMap (lsmul)
theorem solution (z : Z1 (M := M) s t) :
    swH s t (Submodule.Quotient.mk z) = Submodule.Quotient.mk (swZ s t z) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
