-- Prove2me | Theorems.hex_25.hex_85.Thm_CompanionTheory_Rg_FlSep_stSepDefB
-- name    : CompanionTheory.Rg.FlSep.stSepDefB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:15:33.817685+00:00
-- url     : https://prove2.me/theorems/2585db6b-6b4f-509d-b5cc-4600efc1cd3c
-- title:
--   Fl Sep: st Sep Def B
-- statement:
--   The Fl Sep construction uses the st Sep Def B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/UnitaryAdmissibility/ArchimedeanUnitaryDual/ArchimedeanDenseStabilizers/StabOfMemLevelOpen.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/UnitaryAdmissibility/ArchimedeanUnitaryDual/ArchimedeanDenseStabilizers/StabOfMemLevelOpen.lean#L411-L413

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section

theorem CompanionTheory.Rg.FlSep.stSepDefB : CompanionTheory.Rg.Fl.StSepDef := by sorry
