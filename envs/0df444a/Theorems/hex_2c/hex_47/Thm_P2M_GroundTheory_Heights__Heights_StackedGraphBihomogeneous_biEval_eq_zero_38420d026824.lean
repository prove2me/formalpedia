-- Prove2me | Theorems.hex_2c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:18.722923+00:00
-- url     : https://prove2.me/theorems/2c470859-93ce-564f-bfe6-bbc8224bda16
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval eq zero 38420d026824: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval eq zero 38420d026824
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval eq zero 38420d026824 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous bi Eval eq zero 38420d026824 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L98-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L98-L124

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_77.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphBihomog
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
open GroundTheory.Heights₂.Heights.StackedGraphBihomogeneous
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type}

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824 [Fintype T] [DecidableEq T] (b : Module.Basis T ℤ (dualLattice F))
    (b' : Module.Basis T ℤ (dualLattice F')) {a : T → ℤ}
    (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {f : MRing (stackedBlocks T)}
    (hf : f ∈ stackedGraph b' a) : biEval b b' f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«biEval_eq_zero» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_biEval_eq_zero_38420d026824
