-- Prove2me | Theorems.hex_17.hex_dc.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_gm
-- name    : GlobalTheory.CompanionTheory.MajGm.measurable_gm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:08.795316+00:00
-- url     : https://prove2.me/theorems/17dc2ec2-389f-5e3d-b134-5831978c01d7
-- title:
--   Maj Gm: measurable gm
-- statement:
--   The Maj Gm construction uses the measurable gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantLePowNeg.lean#L14-L23

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm

theorem GlobalTheory.CompanionTheory.MajGm.measurable_gm (ε β : ℝ) (m : ℕ) : Measurable (gm ε β m) := by sorry
