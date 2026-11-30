-- Prove2me | Theorems.hex_21.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shifted_weight_parameter
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.shifted_weight_parameter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:41:44.659774+00:00
-- url     : https://prove2.me/theorems/212b6a2e-d1fc-5310-a0de-f1705a380047
-- title:
--   Lem K: shifted weight parameter
-- statement:
--   The Lem K construction uses the shifted weight parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ThreeAddLeGapBound.lean#L43-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ThreeAddLeGapBound.lean#L43-L98

import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Definitions.hex_a9.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K1V
import Definitions.hex_90.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_K2V
import Definitions.hex_b9.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SingleSmulFin
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_19.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SchmidCas
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_6e.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ThreeAddLeGapBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.shifted_weight_parameter {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ} {s c0 : Fin n} {ν : Fin n → ℝ}
    (hint : ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) (hGL : GapLap ε lam h)
    (hcone : InRootCone (ν - lowK ε (lam + Pi.single s 1)))
    (hbd : ∀ k, kirrPs k ν ≤ kirrPs k (lowK ε lam + Pi.single c0 1))
    (hdom : ∀ a b : Fin n, a < b → ε a = ε b → ν b ≤ ν a) :
    (∀ a, ∃ m : ℤ, (ν + rhoC ε - rhoN ε) a - ((n : ℝ) - 1) / 2 = (m : ℝ)) ∧
      StrictAnti (ν + rhoC ε - rhoN ε) ∧ GapAtLeast ε (ν + rhoC ε - rhoN ε) (h - 2) ∧
      hNeed ε < h - 2 + 2 ∧ (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h - 2 ∧
      ν + rhoC ε - rhoN ε = (lam + Pi.single s 1) + (ν - lowK ε (lam + Pi.single s 1)) := by sorry
