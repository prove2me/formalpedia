-- Prove2me | Theorems.hex_33.hex_ba.Thm_P2M_Formalism_L2_SG_Pf_LocModel_unitAt_mem__031b8e40f900
-- name    : P2M_Formalism_L2_SG_Pf_LocModel_unitAt_mem__031b8e40f900
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:44.854847+00:00
-- url     : https://prove2.me/theorems/33bacc65-8253-56fd-96a1-565819d4d3bf
-- title:
--   P2 M Formalism L2 SG Pf Loc Model unit At mem  031b8e40f900: P2 M Formalism L2 SG Pf Loc Model unit At mem  031b8e40f900
-- statement:
--   The P2 M Formalism L2 SG Pf Loc Model unit At mem  031b8e40f900 construction uses the P2 M Formalism L2 SG Pf Loc Model unit At mem  031b8e40f900 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L919-L923
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L919-L923

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_LocModel_unitAt_mem__031b8e40f900 (p : PlF D) :
    uP p ∈ ({((D.host.g 0 : ℕ) : ℚ) / (Lat.gS D : ℚ), ((D.host.g 1 : ℕ) : ℚ) / (Lat.gS D : ℚ),
      1 / (Lat.gS D : ℚ)} : Finset ℚ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocModel».«unitAt_mem₂» := P2M_Formalism_L2_SG_Pf_LocModel_unitAt_mem__031b8e40f900
