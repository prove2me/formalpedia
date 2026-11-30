-- Prove2me | Theorems.hex_04.hex_a6.Thm_GlobalTheory_HoloNormed_contDiffOn_nat
-- name    : GlobalTheory.HoloNormed.contDiffOn_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:36.678869+00:00
-- url     : https://prove2.me/theorems/04a60baa-d7eb-4309-9578-575831d6b7d8
-- title:
--   Holo Normed: cont Diff On nat
-- statement:
--   The Holo Normed construction uses the cont Diff On nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L49-L57

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Theorems.hex_fa.hex_0e.Thm_GlobalTheory_SCV_contDiffOn_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Set Filter
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.HoloNormed

theorem GlobalTheory.HoloNormed.contDiffOn_nat {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {f : E → V},
      DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by sorry
