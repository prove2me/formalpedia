-- Prove2me | Theorems.hex_0f.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_mem_UWset_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.mem_UWset_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:42:53.990965+00:00
-- url     : https://prove2.me/theorems/0f0d482f-c5ed-595b-9df7-ab2aff4c2347
-- title:
--   Lap: mem UWset mul
-- statement:
--   The Lap construction uses the mem UWset mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L245-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L245-L252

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.mem_UWset_mul {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {a b : Mat k r}
    (ha : a ∈ Formalism.QuantumDeterminants.UWset k r z) (hb : b ∈ Formalism.QuantumDeterminants.UWset k r z) : a * b ∈ Formalism.QuantumDeterminants.UWset k r z := by sorry
