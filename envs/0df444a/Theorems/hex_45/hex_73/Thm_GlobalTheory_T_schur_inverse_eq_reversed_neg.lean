-- Prove2me | Theorems.hex_45.hex_73.Thm_GlobalTheory_T_schur_inverse_eq_reversed_neg
-- name    : GlobalTheory.T.schur_inverse_eq_reversed_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:17:05.600566+00:00
-- url     : https://prove2.me/theorems/4573c50f-2fff-54c9-a2a7-297fbd85411f
-- title:
--   T: schur inverse eq reversed neg
-- statement:
--   The T construction uses the schur inverse eq reversed neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNegStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchurInverseEqReversedNegStatement.lean#L14-L15

import Mathlib
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_31.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNegStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schur_inverse_eq_reversed_neg : ∀ (n : ℕ) (z : Fin n → ℂˣ) (l : Fin n → ℤ), Spherical.evalAt (fun i => (z i)⁻¹) (Spherical.schur l) = Spherical.evalAt z (Spherical.schur (fun i => -l (Fin.rev i))) := by sorry
