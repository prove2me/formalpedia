-- Prove2me | Theorems.hex_07.hex_59.Thm_P2M_PositivityTheory_Rg_Sw_HSt_mul_cm___b7b652b9ef38
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_mul_cm___b7b652b9ef38
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:00.480513+00:00
-- url     : https://prove2.me/theorems/07596e90-0320-5d7a-a861-5394a8db48fe
-- title:
--   P2 M Positivity Theory Rg Sw HSt mul cm   b7b652b9ef38: P2 M Positivity Theory Rg Sw HSt mul cm   b7b652b9ef38
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt mul cm   b7b652b9ef38 construction uses the P2 M Positivity Theory Rg Sw HSt mul cm   b7b652b9ef38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CmiMulCm.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/CmiMulCm.lean#L20-L21

import Definitions.hex_7b.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocSec
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_9e.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CmiMulCm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_HSt_mul_cm___b7b652b9ef38 (x : M2 n) : (x * Cm n).toBlocks₁₁ = Complex.I • x.toBlocks₁₁ + x.toBlocks₁₂ := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«mul_cm₁₁» := P2M_PositivityTheory_Rg_Sw_HSt_mul_cm___b7b652b9ef38
