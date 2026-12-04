-- Prove2me | solution 1 for GlobalTheory.ProperCurve.finite_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:58.237785+00:00
-- url     : https://prove2.me/submissions/3d85721a-0753-496d-9f0b-5d9ad2158440

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_68.hex_43.Thm_GlobalTheory_ProperCurve_isClosed_singleton
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem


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
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution [NoetherianSpace C] (hd : topologicalKrullDim C = 1) {Z : Set C}
    (hZ : IsClosed Z) (h : genericPoint C ∉ Z) : Z.Finite := by
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hS.sUnion fun T hT => ?_
  have hg := (hi T hT).isGenericPoint_genericPoint (hc T hT)
  have : (hi T hT).genericPoint ≠ genericPoint C := fun e => h ⟨T, hT, e ▸ hg.mem⟩
  rw [← hg.def, (isClosed_singleton hd this).closure_eq]
  exact Set.finite_singleton _
end GlobalTheory.ProperCurve
