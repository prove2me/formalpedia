-- Prove2me | Theorems.hex_3d.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mul_mem_UH__9afb48dfb313
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mul_mem_UH__9afb48dfb313
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:22:52.025314+00:00
-- url     : https://prove2.me/theorems/3d71e116-7f21-4a43-8ef9-52c8325cbe33
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap mul mem UH  9afb48dfb313: P2 M Reciprocity Theory Chart Restriction DS Lap mul mem UH  9afb48dfb313
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap mul mem UH  9afb48dfb313 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap mul mem UH  9afb48dfb313 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L12-L20

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mul_mem_UH__9afb48dfb313 {k r : ℕ} {g x : Mat k r} (hg : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    (hx : x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) : g * x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«mul_mem_UH'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mul_mem_UH__9afb48dfb313
