-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertFactor.localChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:09.790031+00:00
-- url     : https://prove2.me/submissions/f067e268-c7bc-4479-a8b5-e24f3d765bf2

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Theorems.hex_e9.hex_0f.Thm_GlobalTheory_CompanionTheory_InertFactor_localChar_one
import Theorems.hex_11.hex_34.Thm_GroundTheory_Automorphic_GodementSection_localChar_mul_inv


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertFactor
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.InertFactor
theorem _root_.solution (c : HeckeCharacter K) (w : PlK K) : localChar c⁻¹ w = (localChar c w)⁻¹ := by
  have := GroundTheory.Automorphic.GodementSection.localChar_mul_inv 1 c w
  rwa [one_mul, localChar_one c, one_mul] at this
end GlobalTheory.CompanionTheory.InertFactor
