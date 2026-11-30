-- Prove2me | Theorems.hex_1f.hex_db.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:21.736454+00:00
-- url     : https://prove2.me/theorems/1fdb4b96-113e-5400-b2b2-26dd68ff06bd
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac second 51ba8cbaded8: P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac second 51ba8cbaded8
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac second 51ba8cbaded8 construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Bihomogeneous form Eval Frac second 51ba8cbaded8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphBihomog.lean#L87-L96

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

theorem P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8 (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hb : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (t : T) :
    formEvalFrac b b' (X ⟨Sum.inr (), t⟩) = (a t : ProjField K i) * dualLatticeCoord b' ⟨(), t⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphBihomogeneous».«formEvalFrac_second» := P2M_GroundTheory_Heights__Heights_StackedGraphBihomogeneous_formEvalFrac_second_51ba8cbaded8
