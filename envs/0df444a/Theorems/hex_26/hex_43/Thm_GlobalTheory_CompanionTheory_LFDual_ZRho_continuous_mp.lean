-- Prove2me | Theorems.hex_26.hex_43.Thm_GlobalTheory_CompanionTheory_LFDual_ZRho_continuous_mp
-- name    : GlobalTheory.CompanionTheory.LFDual.ZRho.continuous_mp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:01.349834+00:00
-- url     : https://prove2.me/theorems/26431e48-e587-5143-a820-c5cb443f8ed0
-- title:
--   ZRho: continuous mp
-- statement:
--   The ZRho construction uses the continuous mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalZetaOfAnnulusFunction.lean#L58-L63

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_8a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFinitePlaneMeasure
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFDual GlobalTheory.CompanionTheory.LFDual.ZRho
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFDual.ZRho.continuous_mp (z : ℂ) : Continuous fun τ : Fˣ => mp τ z := by sorry
