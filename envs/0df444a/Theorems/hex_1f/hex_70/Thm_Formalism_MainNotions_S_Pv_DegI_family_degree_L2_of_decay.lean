-- Prove2me | Theorems.hex_1f.hex_70.Thm_Formalism_MainNotions_S_Pv_DegI_family_degree_L2_of_decay
-- name    : Formalism.MainNotions.S.Pv.DegI.family_degree_L2_of_decay
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:38.297981+00:00
-- url     : https://prove2.me/theorems/1f70a68b-3fa4-5e0a-91da-4379fa6e04e5
-- title:
--   Deg I: family degree L2 of decay
-- statement:
--   The Deg I construction uses the family degree L2 of decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/DegIUp.lean#L111-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/DegIUp.lean#L111-L118

import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Definitions.hex_d2.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_DegIUp
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.MainNotions.PlaceDegreeData MeasureTheory
open scoped InnerProductSpace ENNReal
variable [Fact Formalism.MainNotions.BridgeCPX.HCMultDSG] [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]

theorem Formalism.MainNotions.S.Pv.DegI.family_degree_L2_of_decay {eps : ℝ} (Fm : FamP eps) (hCl : 1 ≤ sCl Fm) (h30 : PlaceDegreeData.FamilyDiscreteSeriesDecay Fm) :
    ∀ Cg cb Cu cT CT C0, deg_L2F Fm Cg cb Cu cT CT C0 := by sorry
