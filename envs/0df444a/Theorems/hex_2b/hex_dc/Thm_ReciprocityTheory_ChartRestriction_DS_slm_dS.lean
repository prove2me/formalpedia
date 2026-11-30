-- Prove2me | Theorems.hex_2b.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_slm_dS
-- name    : ReciprocityTheory.ChartRestriction.DS.slm_dS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:27:36.596939+00:00
-- url     : https://prove2.me/theorems/2bdc89a5-84cf-5a7b-8a3f-f24a31c039cd
-- title:
--   DS: slm d S
-- statement:
--   The DS construction uses the slm d S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SlmPhiCont.lean#L327-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SlmPhiCont.lean#L327-L371

import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_18.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ContDiffOnZeroOfContinuousOn
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_4e.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SlmPhiCont
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local notation "JJ" => Formalism.REAL.Jm
variable {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.slm_dS {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : IsSmoothL2 ε F) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Formalism.REAL.inG ε X) :
    dS (rreg ε) X (toL2 ε F) = ∑ c, ∑ d, X c d • toL2 ε (Formalism.REAL.Eab ε c d F) := by sorry
