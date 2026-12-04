-- Prove2me | Theorems.hex_26.hex_80.Thm_GlobalTheory_PsCo_PolyAvg_isWtOn_avg
-- name    : GlobalTheory.PsCo.PolyAvg.isWtOn_avg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:47:08.15768+00:00
-- url     : https://prove2.me/theorems/2680cb45-1dbf-5baa-b3a3-ed43443a3e14
-- title:
--   Poly Avg: is Wt On avg
-- statement:
--   The Poly Avg construction uses the is Wt On avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimStablePolyAveragesWeights.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteDimStablePolyAveragesWeights.lean#L111-L128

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Mat n → (H →L[ℂ] H)}

theorem GlobalTheory.PsCo.PolyAvg.isWtOn_avg (hσ : IsURepOn (UJset ε) σ) (u : H) (s : (Fin n × Fin n) ⊕ (Fin n × Fin n) →₀ ℕ) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ (monWt s) (avg hσ u (monomial s 1)) := by sorry
