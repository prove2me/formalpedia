-- Prove2me | Theorems.hex_31.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:10.096339+00:00
-- url     : https://prove2.me/theorems/31abfc34-ba68-5866-bcac-14b6abb71398
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous stacked Form Eval bipart 11027d95a42c: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous stacked Form Eval bipart 11027d95
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous stacked Form Eval bipart 11027d95a42c construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous stacked Form Eval bipart 11027d95a42c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L142-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L142-L163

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
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i} {T : Type} [Fintype T]
  [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c (b : Module.Basis T ℤ (dualLattice F))
    (b' : Module.Basis T ℤ (dualLattice F')) {a : T → ℤ}
    (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) {f : MRing (stackedBlocks T)}
    (hf : f ∈ stackedGraph b' a) (p : ℕ × ℕ) : stackedFormEval b b' (bipart f p) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«stackedFormEval_bipart» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_stackedFormEval_bipart_11027d95a42c
