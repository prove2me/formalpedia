-- Prove2me | Theorems.hex_0a.hex_aa.Thm_GlobalTheory_PadicFourierLattice_g_ne
-- name    : GlobalTheory.PadicFourierLattice.g_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:00.189454+00:00
-- url     : https://prove2.me/theorems/0aaa8703-fdd8-5367-9e03-e703817ab126
-- title:
--   Padic Fourier Lattice: g ne
-- statement:
--   The Padic Fourier Lattice construction uses the g ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L14-L14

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

theorem GlobalTheory.PadicFourierLattice.g_ne : (g : ℚ_[g]) ≠ 0 := by sorry
