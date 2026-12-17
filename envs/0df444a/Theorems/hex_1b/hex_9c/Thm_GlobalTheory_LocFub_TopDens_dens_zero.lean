-- Prove2me | Theorems.hex_1b.hex_9c.Thm_GlobalTheory_LocFub_TopDens_dens_zero
-- name    : GlobalTheory.LocFub.TopDens.dens_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:59:32.036796+00:00
-- url     : https://prove2.me/theorems/1b9cd268-c72e-5bdf-8637-c527a20a97c1
-- title:
--   Top Dens: dens zero
-- statement:
--   The Top Dens construction uses the dens zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensMulPullHeadL.lean#L21-L21

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.LocFub GlobalTheory.LocFub.TopDens

theorem GlobalTheory.LocFub.TopDens.dens_zero {n : ℕ} : dens (0 : Alt n) = 0 := by sorry
