-- Prove2me | Theorems.hex_01.hex_61.Thm_P2M_PositivityTheory_Rg_Sw_HSt__K_apply_d305703246e2
-- name    : P2M_PositivityTheory_Rg_Sw_HSt__K_apply_d305703246e2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:08.552691+00:00
-- url     : https://prove2.me/theorems/0161b4b1-2bae-50b8-89c5-b34958bbf38f
-- title:
--   P2 M Positivity Theory Rg Sw HSt  K apply d305703246e2: P2 M Positivity Theory Rg Sw HSt  K apply d305703246e2
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt  K apply d305703246e2 construction uses the P2 M Positivity Theory Rg Sw HSt  K apply d305703246e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TopHolPf.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TopHolPf.lean#L29-L29

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_Rg_Sw_HSt__K_apply_d305703246e2 (k : KR n) : ιK n k = mR (k : GR n) := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«ιK_apply» := P2M_PositivityTheory_Rg_Sw_HSt__K_apply_d305703246e2
