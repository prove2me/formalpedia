-- Prove2me | Theorems.hex_31.hex_31.Thm_GlobalTheory_WeakHarmonicConv_laplacian_eq_dirDeriv
-- name    : GlobalTheory.WeakHarmonicConv.laplacian_eq_dirDeriv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:29:37.14096+00:00
-- url     : https://prove2.me/theorems/31315578-2d54-5549-9820-25fc2546a880
-- title:
--   Weak Harmonic Conv: laplacian eq dir Deriv
-- statement:
--   The Weak Harmonic Conv construction uses the laplacian eq dir Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L12-L24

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

theorem GlobalTheory.WeakHarmonicConv.laplacian_eq_dirDeriv {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    Laplacian.laplacian f x =
      fderiv ℝ (fun y => fderiv ℝ f y 1) x 1 +
        fderiv ℝ (fun y => fderiv ℝ f y Complex.I) x Complex.I := by sorry
