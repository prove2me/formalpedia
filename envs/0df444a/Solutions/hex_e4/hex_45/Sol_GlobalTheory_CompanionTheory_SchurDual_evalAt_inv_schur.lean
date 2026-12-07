-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:56.937767+00:00
-- url     : https://prove2.me/submissions/4bdd0384-95a5-4f68-a319-be5ef98b438e

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
import Theorems.hex_0e.hex_0e.Thm_GlobalTheory_CompanionTheory_SchurDual_evalAt_inv
import Theorems.hex_fd.hex_7c.Thm_GlobalTheory_CompanionTheory_SchurDual_negHom_schur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurDual
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SchurDual
theorem _root_.solution (n : ℕ) (z : Fin n → ℂˣ) (l : Fin n → ℤ) :
    evalAt (fun i => (z i)⁻¹) (schur l) = evalAt z (schur (fun i => -l (Fin.rev i))) := by
  rw [evalAt_inv, negHom_schur]
end GlobalTheory.CompanionTheory.SchurDual
