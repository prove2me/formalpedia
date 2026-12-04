-- Prove2me | Theorems.hex_15.hex_9c.Thm_GlobalTheory_Adelic_HeightScaling_finite_support_log
-- name    : GlobalTheory.Adelic.HeightScaling.finite_support_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:36.135189+00:00
-- url     : https://prove2.me/theorems/159c8590-073b-5e75-b7f5-5b7f7a3819fe
-- title:
--   Height Scaling: finite support log
-- statement:
--   The Height Scaling construction uses the finite support log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPointHeightLatticeSmul.lean#L12-L16

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.ChowHt GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.HeightScaling
variable {F K : Type} [Field F] [Field K] [NumberField K] {N n : ℕ}

theorem GlobalTheory.Adelic.HeightScaling.finite_support_log {c : K} (hc : c ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.log (v c)).Finite := by sorry
