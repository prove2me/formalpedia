-- Prove2me | Theorems.hex_0f.hex_31.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_smul__3fc324391e1f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_smul__3fc324391e1f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:29:34.560226+00:00
-- url     : https://prove2.me/theorems/0f312d3f-d874-5914-8879-8d8ea92b811c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo smul  3fc324391e1f: P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo smul  3fc324391e1f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo smul  3fc324391e1f construction uses the P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo smul  3fc324391e1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L98-L105

import Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  {S : Submodule ℂ D} {dual : Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_smul__3fc324391e1f {A : Module.End ℂ (Fin n → D)} (hA : IsGKEndo dual ε σ E S A) (a : ℂ) :
    IsGKEndo dual ε σ E S (a • A) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«dc_isGKEndo_smul'» := P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_smul__3fc324391e1f
