-- Prove2me | Theorems.hex_0a.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_GE_Close_supportedIn_cokernel_idealModule__46cd9ee7c143
-- name    : P2M_GlobalTheory_CompanionTheory_GE_Close_supportedIn_cokernel_idealModule__46cd9ee7c143
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:46.701603+00:00
-- url     : https://prove2.me/theorems/0afb6584-c7af-5875-a189-e1cf8bb5d77f
-- title:
--   P2 M Global Theory Companion Theory GE Close supported In cokernel ideal Module  46cd9ee7c143: P2 M Global Theory Companion Theory GE Close supported In cokernel ideal Module  46cd9ee7c143
-- statement:
--   The P2 M Global Theory Companion Theory GE Close supported In cokernel ideal Module  46cd9ee7c143 construction uses the P2 M Global Theory Companion Theory GE Close supported In cokernel ideal Module  46cd9ee7c143 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeClosedOfStatement.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeClosedOfStatement.lean#L100-L111

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}

theorem P2M_GlobalTheory_CompanionTheory_GE_Close_supportedIn_cokernel_idealModule__46cd9ee7c143 (J : X.IdealSheafData) :
    Scheme.Modules.SupportedIn (cokernel (idealModuleι J)) (J.support : Set X) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«Close».«supportedIn_cokernel_idealModuleι» := P2M_GlobalTheory_CompanionTheory_GE_Close_supportedIn_cokernel_idealModule__46cd9ee7c143
