-- Prove2me | Theorems.hex_1a.hex_24.Thm_GlobalTheory_CoefWop_sq_one_alg
-- name    : GlobalTheory.CoefWop.sq_one_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:47.672988+00:00
-- url     : https://prove2.me/theorems/1a2401c0-61cd-421e-ba78-2f79168fbb1c
-- title:
--   Coef Wop: sq one alg
-- statement:
--   The Coef Wop construction uses the sq one alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L54-L57

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.CoefWop

theorem GlobalTheory.CoefWop.sq_one_alg {c : ℂ} {n : ℕ} (hn : 0 < n) (h : c ^ n = 1) : c ∈ Qbar := by sorry
