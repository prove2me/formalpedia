-- Prove2me | Theorems.hex_1e.hex_fe.Thm_Formalism_L2_SG_LsDatumA_thSpan_at
-- name    : Formalism.L2.SG.LsDatumA.thSpan_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:13.049532+00:00
-- url     : https://prove2.me/theorems/1efe91c1-78a3-5af7-a66b-b7a43c9f35fc
-- title:
--   Ls Datum A: th Span at
-- statement:
--   The Ls Datum A construction uses the th Span at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumATools.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumATools.lean#L42-L56

import Mathlib
import Definitions.hex_29.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATop
import Definitions.hex_f7.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_ExistsIntegralMultiple
import Definitions.hex_a3.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.LsDatumA.thSpan_at (M : Model F E) (r : ℕ) (hM : M.OK) : ThSpan M r := by sorry
