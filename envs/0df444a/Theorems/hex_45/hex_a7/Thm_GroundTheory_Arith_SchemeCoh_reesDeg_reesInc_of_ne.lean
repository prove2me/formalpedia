-- Prove2me | Theorems.hex_45.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_reesDeg_reesInc_of_ne
-- name    : GroundTheory.Arith.SchemeCoh.reesDeg_reesInc_of_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:47.570676+00:00
-- url     : https://prove2.me/theorems/45a7d095-9a33-5edc-baa0-7b69e6563836
-- title:
--   Scheme Coh: rees Deg rees Inc of ne
-- statement:
--   The Scheme Coh construction uses the rees Deg rees Inc of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L142-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalDegree.lean#L142-L145

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_4b.hex_70.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdealMul
import Definitions.hex_39.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CechFamily
import Definitions.hex_d3.hex_6e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalDegree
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [F.IsQuasicoherent]
variable (hF : IsCoherent F)
variable {V : X.Opens} (hV : IsAffineOpen V)

theorem GroundTheory.Arith.SchemeCoh.reesDeg_reesInc_of_ne {n k : ℕ} (h : n ≠ k) (g : Γ(idealPow I F n, V)) :
    reesDeg I hF hV k (reesInc I hF hV n g) = 0 := by sorry
