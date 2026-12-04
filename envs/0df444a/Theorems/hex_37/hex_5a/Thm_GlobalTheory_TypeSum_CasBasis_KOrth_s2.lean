-- Prove2me | Theorems.hex_37.hex_5a.Thm_GlobalTheory_TypeSum_CasBasis_KOrth_s2
-- name    : GlobalTheory.TypeSum.CasBasis.KOrth.s2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:10:58.591507+00:00
-- url     : https://prove2.me/theorems/375a3df0-154e-5b0a-b665-be7c5661d473
-- title:
--   KOrth: s2
-- statement:
--   The KOrth construction uses the s2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormal.lean#L18-L19

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.KOrth

theorem GlobalTheory.TypeSum.CasBasis.KOrth.s2 : invSqrtTwo * invSqrtTwo = 1/2 := by sorry
