-- Prove2me | solution 1 for GlobalTheory.ProperCurve.polynomial_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:31:52.210114+00:00
-- url     : https://prove2.me/submissions/85313739-5238-42a2-a01d-afcb5fa1321c

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
variable {k K : Type} [Field k] [Field K]
variable [Algebra k[X] K]
namespace GlobalTheory.ProperCurve
theorem _root_.solution (V : ValuationSubring K) (hV : ∀ c : k, algebraMap k[X] K (C c) ∈ V)
    (h : algebraMap k[X] K X ∈ V) (q : k[X]) : algebraMap k[X] K q ∈ V := by
  induction q using Polynomial.induction_on with
  | C a => exact hV a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a ih => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem ih h
end GlobalTheory.ProperCurve
