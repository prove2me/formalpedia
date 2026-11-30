-- Prove2me | Theorems.hex_27.hex_1e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_actM_single__e615afd1ed0f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_actM_single__e615afd1ed0f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:31.916691+00:00
-- url     : https://prove2.me/theorems/271e710b-03f0-5639-9298-2f3934064e65
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap act M single  e615afd1ed0f: P2 M Reciprocity Theory Chart Restriction DS TRGap act M single  e615afd1ed0f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap act M single  e615afd1ed0f construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap act M single  e615afd1ed0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L157-L159

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_actM_single__e615afd1ed0f {M : Type*} [AddCommGroup M] [Module ℂ M] (F : Fin n → Fin n → Module.End ℂ M)
    (a i : Fin n) : actM F (Matrix.single a i (1 : ℂ)) = F a i := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«actM_single'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_actM_single__e615afd1ed0f
