-- Prove2me | Theorems.hex_1e.hex_f4.Thm_CompanionTheory_WaveGrid_SpanBall_single_mem_steps
-- name    : CompanionTheory.WaveGrid.SpanBall.single_mem_steps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:01.122463+00:00
-- url     : https://prove2.me/theorems/1ef48b6b-a417-5353-9115-1f7e3417cef7
-- title:
--   Span Ball: single mem steps
-- statement:
--   The Span Ball construction uses the single mem steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/SpanBall.lean#L22-L23

import Definitions.hex_82.hex_bd.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Letter
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Theorems.hex_8b.hex_37.Thm_Formalism_FourierDecayAlt_P_Qb1_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P PI.UpqRep Matrix CompanionTheory.LimBd.Main CompanionTheory.LimBd.SchurHpk
open scoped InnerProductSpace

theorem CompanionTheory.WaveGrid.SpanBall.single_mem_steps {n : ℕ} (s : Fin n) : (Pi.single s 1 : Fin n → ℤ) ∈ steps n := by sorry
