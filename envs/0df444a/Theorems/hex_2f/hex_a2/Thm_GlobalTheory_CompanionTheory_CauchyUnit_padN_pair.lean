-- Prove2me | Theorems.hex_2f.hex_a2.Thm_GlobalTheory_CompanionTheory_CauchyUnit_padN_pair
-- name    : GlobalTheory.CompanionTheory.CauchyUnit.padN_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:31.135318+00:00
-- url     : https://prove2.me/theorems/2fa23cad-a98d-5359-a9be-425e6c70c5fa
-- title:
--   Cauchy Unit: pad N pair
-- statement:
--   The Cauchy Unit construction uses the pad N pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CauchyIdentitySchurGL3GL2.lean#L27-L31

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CauchyUnit

theorem GlobalTheory.CompanionTheory.CauchyUnit.padN_pair (m n : ℕ) :
    (fun i : Fin 3 => ((PositivityTheory.RgJS.padN 3 (![m + n, n] : Fin 2 → ℕ) i : ℕ) : ℤ)) =
      ![((m + n : ℕ) : ℤ), (n : ℤ), 0] := by sorry
