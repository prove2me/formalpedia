-- Prove2me | Theorems.hex_1d.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_frames
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:45.709478+00:00
-- url     : https://prove2.me/theorems/1d7177a0-9c5f-58c9-9c8e-a813750bda10
-- title:
--   Trace Integrality: ms Count of frames
-- statement:
--   The Trace Integrality construction uses the ms Count of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L148-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean#L148-L153

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_frames (D : D7) (C₀ : ℝ) (hC : 3 ≤ C₀)
    (h : ∀ u : D.what₂.Word,
      (∀ i ≤ D.R.m, FrameCoordAt D u C₀ (D.sp.X i) (Tu D u ^ (2 * D.R.f)) (D.R.N i)) ∧
      FrameCoordAt D u C₀ D.sp.X' 1 (D.R.N D.R.m - 1)) : MsCount D C₀ := by sorry
