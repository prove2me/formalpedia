-- Prove2me | Theorems.hex_0e.hex_16.Thm_GlobalTheory_CompanionTheory_LFCen_det_dg
-- name    : GlobalTheory.CompanionTheory.LFCen.det_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:25.93672+00:00
-- url     : https://prove2.me/theorems/0e1653d2-e225-5882-af64-cf1584c89cb2
-- title:
--   LFCen: det dg
-- statement:
--   The LFCen construction uses the det dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCentral.lean#L66-L68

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

theorem GlobalTheory.CompanionTheory.LFCen.det_dg (a : Fˣ) : GeneralLinearGroup.det (dg a a a) = a * a * a := by sorry
