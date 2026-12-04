-- Prove2me | Theorems.hex_3a.hex_4a.Thm_GlobalTheory_PadicFourierLattice_gR_pos
-- name    : GlobalTheory.PadicFourierLattice.gR_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:16.802355+00:00
-- url     : https://prove2.me/theorems/3a4a566a-7bb9-5eab-9298-444c6d285810
-- title:
--   Padic Fourier Lattice: g R pos
-- statement:
--   The Padic Fourier Lattice construction uses the g R pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L16-L16

import Mathlib
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PadicFourierLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {g : ℕ} [hg : Fact g.Prime] {n : ℕ}

theorem GlobalTheory.PadicFourierLattice.gR_pos : (0 : ℝ) < g := by sorry
