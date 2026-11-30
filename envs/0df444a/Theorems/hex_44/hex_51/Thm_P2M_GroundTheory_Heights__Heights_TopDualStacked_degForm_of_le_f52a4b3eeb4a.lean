-- Prove2me | Theorems.hex_44.hex_51.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_of_le_f52a4b3eeb4a
-- name    : P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_of_le_f52a4b3eeb4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:30.125254+00:00
-- url     : https://prove2.me/theorems/4451ade7-95c9-58c6-9776-6aeb5366a9bb
-- title:
--   P2 M Ground Theory Heights  Heights Top Dual Stacked deg Form of le f52a4b3eeb4a: P2 M Ground Theory Heights  Heights Top Dual Stacked deg Form of le f52a4b3eeb4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Top Dual Stacked deg Form of le f52a4b3eeb4a construction uses the P2 M Ground Theory Heights  Heights Top Dual Stacked deg Form of le f52a4b3eeb4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L84-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualTopStacked.lean#L84-L116

import Mathlib
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
import Definitions.hex_be.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopStacked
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
open ReciprocityTheory.ChartRestriction.G.Geo NumberField
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_of_le_f52a4b3eeb4a (hSimple : DualTopSimpleSub.Statement) (hBasis : DualTopBasisChange.Statement)
    (F G : HermLattice K i) (hle : G.lattice ≤ F.lattice) : DegForm F G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TopDualStacked».«degForm_of_le» := P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_of_le_f52a4b3eeb4a
