-- Prove2me | Theorems.hex_1d.hex_51.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dc_genSub_stable__53e303d1a52e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_dc_genSub_stable__53e303d1a52e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:37.876996+00:00
-- url     : https://prove2.me/theorems/1d515293-4caf-5d3c-a196-c3318dc7a8d4
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS dc gen Sub stable  53e303d1a52e: P2 M Reciprocity Theory Chart Restriction DS dc gen Sub stable  53e303d1a52e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS dc gen Sub stable  53e303d1a52e construction uses the P2 M Reciprocity Theory Chart Restriction DS dc gen Sub stable  53e303d1a52e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompC.lean#L47-L51

import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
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
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_dc_genSub_stable__53e303d1a52e {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    {V : Submodule ℂ M} (a b : Fin n) {v : M} (hv : v ∈ genSub E V) : E a b v ∈ genSub E V := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«dc_genSub_stable'» := P2M_ReciprocityTheory_ChartRestriction_DS_dc_genSub_stable__53e303d1a52e
