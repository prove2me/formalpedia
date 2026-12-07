-- Prove2me | Theorems.hex_14.hex_65.Thm_GlobalTheory_CompanionTheory_LFCen_det_diagonal_two
-- name    : GlobalTheory.CompanionTheory.LFCen.det_diagonal_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:30.600033+00:00
-- url     : https://prove2.me/theorems/1465b161-a8ea-5bdd-9202-23201e536bbf
-- title:
--   LFCen: det diagonal two
-- statement:
--   The LFCen construction uses the det diagonal two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L70-L72

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_7c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFCen
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFCen.det_diagonal_two (a : Fˣ) : GeneralLinearGroup.det (dg2 a a) = a * a := by sorry
