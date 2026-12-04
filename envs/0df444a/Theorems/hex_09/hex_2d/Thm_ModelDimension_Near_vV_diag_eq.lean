-- Prove2me | Theorems.hex_09.hex_2d.Thm_ModelDimension_Near_vV_diag_eq
-- name    : ModelDimension.Near.vV_diag_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:51:35.728891+00:00
-- url     : https://prove2.me/theorems/092d41ec-b96e-55c6-961e-ae588ac380ad
-- title:
--   Near: v V diag eq
-- statement:
--   The Near construction uses the v V diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L126-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsLeftInv.lean#L126-L188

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

theorem ModelDimension.Near.vV_diag_eq {g : Matrix (Fin n) (Fin r) K} {C C' : Matrix (Fin r) (Fin r) K} (hC : C.BlockTriangular id)
    (hC' : C'.BlockTriangular id) (h0 : ∀ i, C i i ≠ 0) (h0' : ∀ i, C' i i ≠ 0) {u u' : Matrix (Fin n) (Fin r) V}
    {B : Matrix (Fin r) (Fin n) V} (hB : B * u = 1) (hu' : Prim u') (e : g * C = u.map (algebraMap V K))
    (e' : g * C' = u'.map (algebraMap V K)) (i : Fin r) : vV V (C' i i) = vV V (C i i) := by sorry
