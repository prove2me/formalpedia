-- Prove2me | Theorems.hex_35.hex_aa.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_genSub_stable__02fbeae98f51
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_genSub_stable__02fbeae98f51
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:52:07.118419+00:00
-- url     : https://prove2.me/theorems/35aac069-328a-59dc-ba4c-e3db4a872f0c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 dc gen Sub stable  02fbeae98f51: P2 M Reciprocity Theory Chart Restriction DS G2 dc gen Sub stable  02fbeae98f51
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 dc gen Sub stable  02fbeae98f51 construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 dc gen Sub stable  02fbeae98f51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/DecompC.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/DecompC.lean#L51-L55

import Definitions.hex_59.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_DecompB
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_97.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_DecompC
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_genSub_stable__02fbeae98f51 {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    {V : Submodule ℂ M} (a b : Fin n) {v : M} (hv : v ∈ genSub E V) : E a b v ∈ genSub E V := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«dc_genSub_stable'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_genSub_stable__02fbeae98f51
