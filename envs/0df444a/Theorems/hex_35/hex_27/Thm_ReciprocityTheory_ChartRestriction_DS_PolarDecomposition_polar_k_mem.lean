-- Prove2me | Theorems.hex_35.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_k_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_k_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:46:22.595193+00:00
-- url     : https://prove2.me/theorems/3527fd34-45ec-4254-ab87-f5e1c19b9c75
-- title:
--   Polar Decomposition: polar k mem
-- statement:
--   The Polar Decomposition construction uses the polar k mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/AnalyticVectors/PolarJmConjTranspose.lean#L167-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/AnalyticVectors/PolarJmConjTranspose.lean#L167-L205

import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PolarDecomposition

theorem ReciprocityTheory.ChartRestriction.DS.PolarDecomposition.polar_k_mem {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    g * NormedSpace.exp (-polar_L g) ∈ Kset ε := by sorry
