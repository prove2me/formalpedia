-- Prove2me | Theorems.hex_35.hex_6d.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_unipotent_add
-- name    : GlobalTheory.CompanionTheory.NewformLiftCuspidality.unipotent_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:16.077823+00:00
-- url     : https://prove2.me/theorems/356d91e5-8d28-5c7d-bbb3-57b3e3c9bc6e
-- title:
--   Newform Lift Cuspidality: unipotent add
-- statement:
--   The Newform Lift Cuspidality construction uses the unipotent add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftCuspidality.lean#L38-L40

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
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
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.NewformLiftCuspidality.unipotent_add (x y : 𝔸[ℚ]) : (uni2 (x + y) : G2) = uni2 x * uni2 y := by sorry
