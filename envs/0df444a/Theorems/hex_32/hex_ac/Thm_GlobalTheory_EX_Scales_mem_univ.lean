-- Prove2me | Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
-- name    : GlobalTheory.EX.Scales.mem_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:32:02.009344+00:00
-- url     : https://prove2.me/theorems/32acf113-223b-4475-8286-9e7079be5e06
-- title:
--   Scales: mem univ
-- statement:
--   The Scales construction uses the mem univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L52-L53

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}

theorem GlobalTheory.EX.Scales.mem_univ {J : ℝ} {hJ : 1 ≤ J} {s : Scale} : (univ la J hJ).Mem s ↔ s.J = J := by sorry
