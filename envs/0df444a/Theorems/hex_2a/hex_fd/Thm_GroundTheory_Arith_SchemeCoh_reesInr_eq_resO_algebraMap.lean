-- Prove2me | Theorems.hex_2a.hex_fd.Thm_GroundTheory_Arith_SchemeCoh_reesInr_eq_resO_algebraMap
-- name    : GroundTheory.Arith.SchemeCoh.reesInr_eq_resO_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:38:00.673576+00:00
-- url     : https://prove2.me/theorems/2afd60ef-72ca-5c33-b50b-c40b2cf361dd
-- title:
--   Scheme Coh: rees Inr eq res O algebra Map
-- statement:
--   The Scheme Coh construction uses the rees Inr eq res O algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesNatural.lean#L130-L133

import Mathlib
import Definitions.hex_a3.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheaf
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (X : Scheme.{u}) [X.Over (Spec (.of A))]
variable {I X}
attribute [local instance] algebraOfOver

theorem GroundTheory.Arith.SchemeCoh.reesInr_eq_resO_algebraMap (V : X.Opens) (r : reesAlgebra I) :
    reesInr I V r = resO (le_top : reesPr I X ⁻¹ᵁ V ≤ ⊤)
      (algebraMap (reesAlgebra I) Γ(reesScheme I X, ⊤) r) := by sorry
