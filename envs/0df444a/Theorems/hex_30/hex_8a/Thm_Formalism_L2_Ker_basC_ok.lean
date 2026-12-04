-- Prove2me | Theorems.hex_30.hex_8a.Thm_Formalism_L2_Ker_basC_ok
-- name    : Formalism.L2.Ker.basC_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:49.564899+00:00
-- url     : https://prove2.me/theorems/308a59bb-0581-52a5-9d94-88e2526f7959
-- title:
--   Ker: bas C ok
-- statement:
--   The Ker construction uses the bas C ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/DiagramFitsSourceRank.lean#L36-L36

import Mathlib
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)

theorem Formalism.L2.Ker.basC_ok (h : BasEx P O) : BasOk P O (basC P O) := by sorry
