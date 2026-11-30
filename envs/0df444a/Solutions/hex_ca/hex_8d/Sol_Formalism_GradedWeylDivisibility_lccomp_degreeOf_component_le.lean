-- Prove2me | solution 1 for Formalism.GradedWeylDivisibility.lccomp_degreeOf_component_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:01:33.784645+00:00
-- url     : https://prove2.me/submissions/c682b743-d4b3-4a23-b948-3896865c7ddb

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
import Definitions.hex_ad.hex_80.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCcompLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
namespace Formalism.GradedWeylDivisibility
theorem _root_.solution {R : Type*} [CommRing R] {σ M : Type*} [AddCommMonoid M]
    (w : σ → M) (ω : M) (p : MvPolynomial σ R) (i : σ) :
    degreeOf i (weightedHomogeneousComponent w ω p) ≤ degreeOf i p := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  apply monomial_le_degreeOf i
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm
  · exact mem_support_iff.mpr hm
  · exact absurd rfl hm
end Formalism.GradedWeylDivisibility
