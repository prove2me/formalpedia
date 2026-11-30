-- Prove2me | Theorems.hex_3f.hex_79.Thm_GlobalTheory_CompanionTheory_BZMirFun_continuous_levi
-- name    : GlobalTheory.CompanionTheory.BZMirFun.continuous_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:43:11.069185+00:00
-- url     : https://prove2.me/theorems/3f79ded1-40a1-5b03-b418-117a1afca664
-- title:
--   BZMir Fun: continuous levi
-- statement:
--   The BZMir Fun construction uses the continuous levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPsiMinus.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothPsiMinus.lean#L24-L26

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjInvariantCharacterTransport
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirFun
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZMirFun.continuous_levi (n : ℕ) : Continuous (levi k n) := by sorry
