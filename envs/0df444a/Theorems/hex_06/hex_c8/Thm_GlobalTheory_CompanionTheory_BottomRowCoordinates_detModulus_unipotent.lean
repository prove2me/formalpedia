-- Prove2me | Theorems.hex_06.hex_c8.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_detModulus_unipotent
-- name    : GlobalTheory.CompanionTheory.BottomRowCoordinates.detModulus_unipotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:55.028563+00:00
-- url     : https://prove2.me/theorems/06c89e05-f686-5094-aa75-677b23af60f3
-- title:
--   Bottom Row Coordinates: det Modulus unipotent
-- statement:
--   The Bottom Row Coordinates construction uses the det Modulus unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergUnfolding.lean#L35-L39

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates

theorem GlobalTheory.CompanionTheory.BottomRowCoordinates.detModulus_unipotent (x : 𝔸[ℚ]) : Dt (uni2 x) = 1 := by sorry
