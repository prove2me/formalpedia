-- Prove2me | Theorems.hex_04.hex_67.Thm_P2M_Formalism_L2_SG_Pf_LocModel_LM__E_int_mem_O_35d7d0a7e727
-- name    : P2M_Formalism_L2_SG_Pf_LocModel_LM__E_int_mem_O_35d7d0a7e727
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:41.724602+00:00
-- url     : https://prove2.me/theorems/04672392-e86d-5dfc-965d-d1f76348d77a
-- title:
--   P2 M Formalism L2 SG Pf Loc Model LM  E int mem O 35d7d0a7e727: P2 M Formalism L2 SG Pf Loc Model LM  E int mem O 35d7d0a7e727
-- statement:
--   The P2 M Formalism L2 SG Pf Loc Model LM  E int mem O 35d7d0a7e727 construction uses the P2 M Formalism L2 SG Pf Loc Model LM  E int mem O 35d7d0a7e727 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L705-L705
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModel.lean#L705-L705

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem P2M_Formalism_L2_SG_Pf_LocModel_LM__E_int_mem_O_35d7d0a7e727 (p : PlF D) (a : 𝓞 D.host.E) : (D.s.atP p).ιE (a : D.host.E) ∈ (D.s.atP p).O := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocModel».«LM».«ιE_int_mem_O» := P2M_Formalism_L2_SG_Pf_LocModel_LM__E_int_mem_O_35d7d0a7e727
