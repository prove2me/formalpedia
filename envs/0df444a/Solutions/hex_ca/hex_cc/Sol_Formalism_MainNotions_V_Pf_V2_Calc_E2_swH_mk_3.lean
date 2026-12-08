-- Prove2me | solution 3 for Formalism.MainNotions.V.Pf.V2.Calc.E2.swH_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:02:56.220545+00:00
-- url     : https://prove2.me/submissions/1fbb5630-e9e2-45f1-9603-3d71969bb7f5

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold swH; try unfold Submodule.Quotient.mk; try unfold swZ; first | rfl | ring | abel | norm_num | simp_all | grind)
