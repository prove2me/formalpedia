-- Prove2me | Theorems.hex_16.hex_68.Thm_P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
-- name    : P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:09:41.319113+00:00
-- url     : https://prove2.me/theorems/1668b464-edd9-566d-962d-4654b176654d
-- title:
--   P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval first 605def9e0c1e: P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval first 605def
-- statement:
--   The P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval first 605def9e0c1e construction uses the P2 M Ground Theory Heights  Heights Dual Stacked Exc Lead Example stacked Form Eval first 605def9e0c1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsDualStackedExcLead.lean#L41-L44

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcLeadExample

theorem P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}
    (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) (t : T) :
    stackedFormEval b b' (graphFirst t) = ∑ j, C ((b' t : Fin i → K) j) * X j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«DualStackedExcLeadExample».«stackedFormEval_first» := P2M_GroundTheory_Heights__Heights_DualStackedExcLeadExample_stackedFormEval_first_605def9e0c1e
