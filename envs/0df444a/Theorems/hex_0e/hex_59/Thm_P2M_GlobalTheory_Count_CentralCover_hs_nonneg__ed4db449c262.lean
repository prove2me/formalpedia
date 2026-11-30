-- Prove2me | Theorems.hex_0e.hex_59.Thm_P2M_GlobalTheory_Count_CentralCover_hs_nonneg__ed4db449c262
-- name    : P2M_GlobalTheory_Count_CentralCover_hs_nonneg__ed4db449c262
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:37.720245+00:00
-- url     : https://prove2.me/theorems/0e59f05b-fea9-55d8-a70f-d18a8e0bb4bc
-- title:
--   P2 M Global Theory Count Central Cover hs nonneg  ed4db449c262: P2 M Global Theory Count Central Cover hs nonneg  ed4db449c262
-- statement:
--   The P2 M Global Theory Count Central Cover hs nonneg  ed4db449c262 construction uses the P2 M Global Theory Count Central Cover hs nonneg  ed4db449c262 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalCenterIntegralCoveringRadius.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NilradicalCenterIntegralCoveringRadius.lean#L124-L125

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticePropertiesStatement
import Definitions.hex_04.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlacesStatement
import Definitions.hex_ea.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.CentralCover
variable {n : ℕ}

theorem P2M_GlobalTheory_Count_CentralCover_hs_nonneg__ed4db449c262 (a : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs a := by sorry

alias «GlobalTheory».«Count».«CentralCover».«hs_nonneg'» := P2M_GlobalTheory_Count_CentralCover_hs_nonneg__ed4db449c262
