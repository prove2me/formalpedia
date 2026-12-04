-- Prove2me | Theorems.hex_11.hex_54.Thm_GroundTheory_Arith_SchemeCoh_reesCoefFam_reesMul
-- name    : GroundTheory.Arith.SchemeCoh.reesCoefFam_reesMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:08:53.427474+00:00
-- url     : https://prove2.me/theorems/11546302-95b5-5939-8325-353b1dcaaf53
-- title:
--   Scheme Coh: rees Coef Fam rees Mul
-- statement:
--   The Scheme Coh construction uses the rees Coef Fam rees Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechSmul.lean#L53-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalCechSmul.lean#L53-L70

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
variable {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) (p : ℕ)
set_option maxHeartbeats 4000000

theorem GroundTheory.Arith.SchemeCoh.reesCoefFam_reesMul (r : reesAlgebra I) (N : ℕ) (x : cechH (reesPre I F) 𝔘 p) :
    (reesCoefFam I hF 𝔘 hU N).cechH p (cechHMap 𝔘 (modulesAbMap (reesMul I F r)).hom p x) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        ((r : Polynomial A).coeff ij.1) • (reesCoefFam I hF 𝔘 hU ij.2).cechH p x := by sorry
