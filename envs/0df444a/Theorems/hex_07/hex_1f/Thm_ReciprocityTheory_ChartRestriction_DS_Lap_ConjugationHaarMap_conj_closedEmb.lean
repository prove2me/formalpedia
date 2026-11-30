-- Prove2me | Theorems.hex_07.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugationHaarMap_conj_closedEmb
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap.conj_closedEmb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:36:26.068084+00:00
-- url     : https://prove2.me/theorems/071fca38-9e1f-52d5-9fc6-73b7ccbf8488
-- title:
--   Conjugation Haar Map: conj closed Emb
-- statement:
--   The Conjugation Haar Map construction uses the conj closed Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarMap.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/HaarMap.lean#L17-L34

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap.conj_closedEmb (P : Mat k r) (hP : IsUnit P.det) :
    IsClosedEmbedding (fun x : Mat k r => ((P⁻¹ * x * P : Mat k r) : Mt k r)) := by sorry
