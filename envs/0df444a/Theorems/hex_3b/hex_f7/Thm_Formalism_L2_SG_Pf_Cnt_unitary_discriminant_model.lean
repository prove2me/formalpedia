-- Prove2me | Theorems.hex_3b.hex_f7.Thm_Formalism_L2_SG_Pf_Cnt_unitary_discriminant_model
-- name    : Formalism.L2.SG.Pf.Cnt.unitary_discriminant_model
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:06:56.472129+00:00
-- url     : https://prove2.me/theorems/3bf7cd0f-cdfe-5c2c-82d9-07a9b167210b
-- title:
--   Cnt: unitary discriminant model
-- statement:
--   The Cnt construction uses the unitary discriminant model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FibreCountingData.lean#L31-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/FibreCountingData.lean#L31-L81

import Mathlib
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataFurther
import Definitions.hex_83.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.G5 Formalism.L2.SG.Pf.discriminantNormShapes Formalism.L2.SG.Pf.fibreCountingData

theorem Formalism.L2.SG.Pf.Cnt.unitary_discriminant_model : UDModel := by sorry
