-- Prove2me | Theorems.hex_32.hex_af.Thm_Formalism_L2_SG_Pf_NcX_SplitSk_splitOm_of
-- name    : Formalism.L2.SG.Pf.NcX.SplitSk.splitOm_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:36:46.127552+00:00
-- url     : https://prove2.me/theorems/32af4718-4401-5a36-9bd4-a3b7b53b75b2
-- title:
--   Split Sk: split Om of
-- statement:
--   The Split Sk construction uses the split Om of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplitSk.lean#L278-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplitSk.lean#L278-L375

import Mathlib
import Definitions.hex_bb.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplit
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplitSk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.NcX.SplitSk.splitOm_of (h0 : AdTup) (h1 : OmDecomp) (h2 : OmFinVol) : Formalism.L2.SG.Pf.NcSplit.SplitOm := by sorry
