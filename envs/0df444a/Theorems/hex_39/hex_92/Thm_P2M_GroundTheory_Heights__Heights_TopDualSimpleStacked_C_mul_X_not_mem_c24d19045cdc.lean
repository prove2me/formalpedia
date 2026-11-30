-- Prove2me | Theorems.hex_39.hex_92.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc
-- name    : P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:05.269812+00:00
-- url     : https://prove2.me/theorems/39923020-9a1e-58b9-9e72-31b375712994
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Simple Stacked C mul X not mem c24d19045cdc: P2 M Ground Theory Heights  Heights Top Dual Simple Stacked C mul X not mem c24d19045cdc
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Simple Stacked C mul X not mem c24d19045cdc construction uses the P2 M Ground Theory Heights  Heights Top Dual Simple Stacked C mul X not mem c24d19045cdc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopSimpleStacked.lean#L39-L47

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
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
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc {P : Ideal (MRing (dualBlocks T))} (hP : P.IsPrime) (hhor : IsHorizontal P)
    {c : ℤ} (hc : c ≠ 0) {t : T} (ht : (X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ P) :
    (C c * X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualSimpleStacked».«C_mul_X_not_mem» := P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc
