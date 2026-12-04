-- Prove2me | Theorems.hex_30.hex_44.Thm_ModelDimension_Near_diag_mul
-- name    : ModelDimension.Near.diag_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:23:51.854228+00:00
-- url     : https://prove2.me/theorems/3044c876-363e-4db6-b918-899ea2b88ce0
-- title:
--   Near: diag mul
-- statement:
--   The Near construction uses the diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L116-L124

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]

theorem ModelDimension.Near.diag_mul {A B : Matrix (Fin r) (Fin r) K} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin r) :
    (A * B) i i = A i i * B i i := by sorry
