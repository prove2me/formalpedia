-- Prove2me | Theorems.hex_28.hex_34.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c
-- name    : P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:59.448832+00:00
-- url     : https://prove2.me/theorems/2834115b-d4e3-557e-a3de-06443272d9c2
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Graph Image fibre deg 6188fbd1e77c: P2 M Ground Theory Heights  Heights Stacked Graph Image fibre deg 6188fbd1e77c
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Graph Image fibre deg 6188fbd1e77c construction uses the P2 M Ground Theory Heights  Heights Stacked Graph Image fibre deg 6188fbd1e77c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphImage.lean#L78-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphImage.lean#L78-L179

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_68.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphImage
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphImage
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c (hGr : GraphStatement) (hDim : FibreDimStatement) {F F' : HermLattice K i}
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hi : 1 ≤ i) (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K))
    (G : GenFibre inrV (stackedGraph b' a))
    (J : IFamily G.Φ (fibreIdx (stackedBlocks T) (Sum.inr : Unit → Unit ⊕ Unit)))
    (hJ : IsFieldIntersection J) :
    J (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) 0 Fin.elim0 = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedGraphImage».«fibre_deg» := P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c
