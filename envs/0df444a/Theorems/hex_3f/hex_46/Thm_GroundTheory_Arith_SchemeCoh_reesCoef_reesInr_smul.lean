-- Prove2me | Theorems.hex_3f.hex_46.Thm_GroundTheory_Arith_SchemeCoh_reesCoef_reesInr_smul
-- name    : GroundTheory.Arith.SchemeCoh.reesCoef_reesInr_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:09:08.500182+00:00
-- url     : https://prove2.me/theorems/3f46103e-3658-57f0-b1f6-3505aa5ce96f
-- title:
--   Scheme Coh: rees Coef rees Inr smul
-- statement:
--   The Scheme Coh construction uses the rees Coef rees Inr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechSmul.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechSmul.lean#L40-L46

import Mathlib
import Definitions.hex_18.hex_80.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechLemmas
import Definitions.hex_1f.hex_62.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCechSmul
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
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules} [F.IsQuasicoherent] (hF : IsCoherent F)

theorem GroundTheory.Arith.SchemeCoh.reesCoef_reesInr_smul {V : X.Opens} (hV : IsAffineOpen V) (r : reesAlgebra I) (N : ℕ)
    (s : Γ(reesSheaf I F, reesPr I X ⁻¹ᵁ V)) :
    reesCoef I hF hV N (reesInr I V r • s) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N, ((r : Polynomial A).coeff ij.1) • reesCoef I hF hV ij.2 s := by sorry
