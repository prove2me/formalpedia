-- Prove2me | Theorems.hex_41.hex_f1.Thm_GlobalTheory_WeakHarmonicConv_dirDeriv_comp_sub
-- name    : GlobalTheory.WeakHarmonicConv.dirDeriv_comp_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:38.440188+00:00
-- url     : https://prove2.me/theorems/41f1d6d5-9120-58ea-b23f-003a8a1aeb18
-- title:
--   Weak Harmonic Conv: dir Deriv comp sub
-- statement:
--   The Weak Harmonic Conv construction uses the dir Deriv comp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L34-L42

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.WeakHarmonicConv

theorem GlobalTheory.WeakHarmonicConv.dirDeriv_comp_sub {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (x v : ℂ) :
    (fun y => fderiv ℝ (fun w => g (x - w)) y v) = fun y => - fderiv ℝ g (x - y) v := by sorry
