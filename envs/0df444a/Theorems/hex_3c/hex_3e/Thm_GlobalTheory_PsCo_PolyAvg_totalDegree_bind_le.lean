-- Prove2me | Theorems.hex_3c.hex_3e.Thm_GlobalTheory_PsCo_PolyAvg_totalDegree_bind_le
-- name    : GlobalTheory.PsCo.PolyAvg.totalDegree_bind_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:15.162654+00:00
-- url     : https://prove2.me/theorems/3c3e969b-98e5-5651-9f2b-bb847ee41263
-- title:
--   Poly Avg: total Degree bind le
-- statement:
--   The Poly Avg construction uses the total Degree bind le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimStablePolyAveragesWeights.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimStablePolyAveragesWeights.lean#L18-L30

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteDimStablePolyAveragesWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (KG toMK muK)
open GlobalTheory.PsCo.Pc1
open ReciprocityTheory.ChartRestriction.DS (IsURepOn UJset)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PolyAvg
variable {n : ℕ}

theorem GlobalTheory.PsCo.PolyAvg.totalDegree_bind_le {α β : Type} (g : α → MvPolynomial β ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (Q : MvPolynomial α ℂ) : (bind₁ g Q).totalDegree ≤ Q.totalDegree := by sorry
