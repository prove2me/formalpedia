-- Prove2me | Theorems.hex_22.hex_ab.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mid__b2dc141fae06
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mid__b2dc141fae06
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:40:00.52366+00:00
-- url     : https://prove2.me/theorems/22ab1f2f-5dfc-53f8-9205-7de2aad35b4c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mid  b2dc141fae06: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mid  b2dc14
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mid  b2dc141fae06 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Hpk Matrix Vector Identities Hpk mid  b2dc141fae06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L26-L29

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
import Definitions.hex_3e.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
open Formalism.QuantumDeterminants

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mid__b2dc141fae06 (k r : ℕ) {i : Fin (2 * r + k + 1)} (h : ¬(i.val < r ∨ r + k < i.val)) (j : Fin (2 * r + k + 1)) :
    Hpk k r i j = if j.val = i.val then (if i.val = r + k then -1 else 1) else 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«HpkMatrixVectorIdentities».«Hpk_mid'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_mid__b2dc141fae06
