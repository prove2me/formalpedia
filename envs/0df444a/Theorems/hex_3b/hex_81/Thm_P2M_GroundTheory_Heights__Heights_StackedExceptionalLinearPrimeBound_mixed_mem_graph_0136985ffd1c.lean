-- Prove2me | Theorems.hex_3b.hex_81.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:40:55.233144+00:00
-- url     : https://prove2.me/theorems/3b810d6c-a0f3-5add-9828-0fe76f574b9c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound mixed mem graph 0136985ffd1c: P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound mixed mem graph 0136
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound mixed mem graph 0136985ffd1c construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Linear Prime Bound mixed mem graph 0136985ffd1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean#L77-L89

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} (a : T → ℤ)
    (m n m' n' : T → ℤ)
    (hq : formCoord (∑ s, (m s * a s) • (b' s : Fin i → K)) * formCoord (∑ s, n s • (b' s : Fin i → K)) =
      formCoord (∑ s, (m' s * a s) • (b' s : Fin i → K)) * formCoord (∑ s, n' s • (b' s : Fin i → K))) :
    linS m * fstEmb (linD n) - linS m' * fstEmb (linD n') ∈ stackedGraph b' a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalLinearPrimeBound».«mixed_mem_graph» := P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c
