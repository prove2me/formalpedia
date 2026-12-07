-- Prove2me | Theorems.hex_43.hex_f2.Thm_GlobalTheory_CompanionTheory_LFPsi_mp_tv
-- name    : GlobalTheory.CompanionTheory.LFPsi.mp_tv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:37.181645+00:00
-- url     : https://prove2.me/theorems/43f25e77-0607-51a9-bfe8-fb4e0fd263ae
-- title:
--   LFPsi: mp tv
-- statement:
--   The LFPsi construction uses the mp tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalWhittakerCharacter.lean#L45-L65

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_dc.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFPsi
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFPsi.mp_tv (ψ : AddChar F Circle) (a y z : F) :
    MeasurePreserving (tv a y z) (vol2 ψ) (vol2 ψ) := by sorry
