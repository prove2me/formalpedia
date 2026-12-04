-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.SerreVan.comp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:25.765345+00:00
-- url     : https://prove2.me/submissions/6dcae28d-111b-4211-815e-069713f733c3

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_35.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjectiveCharts
import Definitions.hex_30.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Saturation
import Definitions.hex_a8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.SerreVan
variable {B : Type} [CommRing B] {M : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.GE.SerreVan
theorem _root_.solution {a : MvPolynomial (Fin M) B} {e : ℕ} (ha : a.IsHomogeneous e) (d : ℕ)
    (f : MvPolynomial (Fin M) B) :
    homogeneousComponent (e + d) (a * f) = a * homogeneousComponent d f := by
  have h := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin M) B)
    (i := e) (j := d) (a := a) (b := f) ha
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact h
end GlobalTheory.CompanionTheory.GE.SerreVan
