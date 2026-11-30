-- Prove2me | Theorems.hex_1e.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__pLie_zero_37045548085e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__pLie_zero_37045548085e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:38.688129+00:00
-- url     : https://prove2.me/theorems/1e16986a-11a2-58d0-a822-aba213a6c654
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Bound  p Lie zero 37045548085e: P2 M Global Theory Companion Theory Ar Flat Bound  p Lie zero 37045548085e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Bound  p Lie zero 37045548085e construction uses the P2 M Global Theory Companion Theory Ar Flat Bound  p Lie zero 37045548085e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L28-L37

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Definitions.hex_59.hex_2f.Def_Development_AutomorphicSpectrum_RootSurvey_GeometrySurvey_ExistsTopDegreeCoefficientFormAndEqOnTopForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__pLie_zero_37045548085e {j : ℕ} (hj : j ≤ N) (s : Ψ ⊕ Ψ) : (pLie j 0 s : RP Ψ N) = C (rk N j s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«Bound₂».«pLie_zero» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__pLie_zero_37045548085e
