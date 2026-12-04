-- Prove2me | Theorems.hex_38.hex_dc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_finrank_eq_of_sandwich
-- name    : Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.finrank_eq_of_sandwich
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:14:10.198045+00:00
-- url     : https://prove2.me/theorems/38dc23c3-8798-5257-add7-c5cf44ae50f9
-- title:
--   Tr D: finrank eq of sandwich
-- statement:
--   The Tr D construction uses the finrank eq of sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CovolBRb.lean#L519-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/CovolBRb.lean#L519-L540

import Mathlib
import Definitions.hex_73.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRa
import Definitions.hex_34.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolIdxK
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
open Formalism.L2.SG.Pf.NcReal.JX.CovB.IdxK

theorem Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.finrank_eq_of_sandwich (A B : Submodule (𝓞 D.host.E) (VS D).V) (hA : A.FG) (hB : B.FG) (hAB : A ≤ B)
    (c : ℕ) (hc : c ≠ 0) (hcB : Ideal.span {(c : 𝓞 D.host.E)} • B ≤ A) :
    Module.finrank ℤ (A.restrictScalars ℤ) = Module.finrank ℤ (B.restrictScalars ℤ) := by sorry
