-- Prove2me | Theorems.hex_3b.hex_c0.Thm_GlobalTheory_LocGL_ProjLine_ballFn_eq_ballFn_zero
-- name    : GlobalTheory.LocGL.ProjLine.ballFn_eq_ballFn_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:44:00.703236+00:00
-- url     : https://prove2.me/theorems/3bc0ed53-5e2e-516f-8284-e8128c829d42
-- title:
--   Proj Line: ball Fn eq ball Fn zero
-- statement:
--   The Proj Line construction uses the ball Fn eq ball Fn zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BallFnMemAndOneMemOfSubMem.lean#L24-L33

import Mathlib
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel OnePoint GlobalTheory.LocGL.ProjLine
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.LocGL.ProjLine.ballFn_eq_ballFn_zero {a r : k} (h : valuation k a ≤ valuation k r) : ballFn a r = ballFn 0 r := by sorry
