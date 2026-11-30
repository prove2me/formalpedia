-- Prove2me | Theorems.hex_2b.hex_ae.Thm_GlobalTheory_CompanionTheory_HolMean_DilatedGaussian_continuous_dilated
-- name    : GlobalTheory.CompanionTheory.HolMean.DilatedGaussian.continuous_dilated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:47:56.916063+00:00
-- url     : https://prove2.me/theorems/2bae6e65-fd75-4127-89ee-6b23e8e635ff
-- title:
--   Dilated Gaussian: continuous dilated
-- statement:
--   The Dilated Gaussian construction uses the continuous dilated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivIntegralGaussianExponential.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivIntegralGaussianExponential.lean#L37-L44

import Mathlib
import Definitions.hex_d8.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AesmIteratedDerivReal
import Definitions.hex_1c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivIntegralGaussianExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolMean GlobalTheory.CompanionTheory.HolMean.DilatedGaussian

theorem GlobalTheory.CompanionTheory.HolMean.DilatedGaussian.continuous_dilated (m n : ℕ) (X : Fin n → ℝ) (z : ℂ) :
    Continuous (fun v : Fin m → Fin n → ℂ => dilated m n X v z) := by sorry
