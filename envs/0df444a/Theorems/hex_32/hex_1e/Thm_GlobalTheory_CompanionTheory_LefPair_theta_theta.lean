-- Prove2me | Theorems.hex_32.hex_1e.Thm_GlobalTheory_CompanionTheory_LefPair_theta_theta
-- name    : GlobalTheory.CompanionTheory.LefPair.theta_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:37:36.728914+00:00
-- url     : https://prove2.me/theorems/321e721d-33b0-55f0-9a76-e5434613eb91
-- title:
--   Lef Pair: theta theta
-- statement:
--   The Lef Pair construction uses the theta theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableGL.lean#L22-L26

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)

theorem GlobalTheory.CompanionTheory.LefPair.theta_theta (g : GL (Fin n) ℂ) : θ n (θ n g) = g := by sorry
