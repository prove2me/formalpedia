-- Prove2me | Theorems.hex_35.hex_1e.Thm_PositivityTheory_Rg_Sw_HSt_L3_fz_zero
-- name    : PositivityTheory.Rg.Sw.HSt.L3.fz_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:01.671159+00:00
-- url     : https://prove2.me/theorems/351e87db-d292-5e3a-9b84-5849cb572c1f
-- title:
--   L3: fz zero
-- statement:
--   The L3 construction uses the fz zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SecondCoordMulInner.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/SecondCoordMulInner.lean#L16-L17

import Definitions.hex_bf.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InnerGen
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_53.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SecondCoordMulInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.L3
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.L3.fz_zero (e : ℤ) (x : M2 n) : fz m e 0 x = x.det ^ e * (u1 x).det ^ (-(m : ℤ)) := by sorry
