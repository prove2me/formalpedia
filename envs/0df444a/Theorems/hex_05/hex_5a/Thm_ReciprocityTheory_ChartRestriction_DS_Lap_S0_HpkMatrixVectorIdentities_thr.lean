-- Prove2me | Theorems.hex_05.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_thr
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.thr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:22.976806+00:00
-- url     : https://prove2.me/theorems/055a947e-4e32-5152-8bb4-51bda7730bd7
-- title:
--   Hpk Matrix Vector Identities: thr
-- statement:
--   The Hpk Matrix Vector Identities construction uses the thr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean#L93-L105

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.thr (k r : ℕ) (a : ℝ) (ha : 4 * max (bG k r) (bS k r) < a - 1) :
    4 * max (ReciprocityTheory.ChartRestriction.DS.Mult1.S0.bG k r) (ReciprocityTheory.ChartRestriction.DS.Mult1.S0.bS k r) < a := by sorry
