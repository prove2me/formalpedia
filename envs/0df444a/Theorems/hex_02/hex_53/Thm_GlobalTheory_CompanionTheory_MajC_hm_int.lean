-- Prove2me | Theorems.hex_02.hex_53.Thm_GlobalTheory_CompanionTheory_MajC_hm_int
-- name    : GlobalTheory.CompanionTheory.MajC.hm_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:46.630896+00:00
-- url     : https://prove2.me/theorems/025329e2-c997-577c-a9f9-e3c6948e19e9
-- title:
--   Maj C: hm int
-- statement:
--   The Maj C construction uses the hm int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantScaled.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MajorantScaled.lean#L80-L107

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_52.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBoundStatement
import Definitions.hex_03.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantFiberBoundStatement
import Definitions.hex_61.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwapStatement
import Definitions.hex_fd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNegStatement
import Definitions.hex_d7.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDetInvMulMajorantStatement
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC

theorem GlobalTheory.CompanionTheory.MajC.hm_int (ε : ℝ) (hε : 0 < ε) (m : ℕ) (h3 : 3 ≤ m) (hm2 : 2 * ε ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern ε T₀ z) ≤ ENNReal.ofReal K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 * m ≤ N → ∀ β : ℝ, 0 < β →
      ∫⁻ h : M22, ENNReal.ofReal (hm ε N β h) ≤ ENNReal.ofReal (C * β ^ (-ε)) := by sorry
