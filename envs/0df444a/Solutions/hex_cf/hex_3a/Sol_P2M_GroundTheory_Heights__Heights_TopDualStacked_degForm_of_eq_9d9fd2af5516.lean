-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_of_eq_9d9fd2af5516
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:14:58.604894+00:00
-- url     : https://prove2.me/submissions/4a1218b9-1658-44aa-bfb6-b946d1f548e7

import Mathlib
import Definitions.hex_43.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopStacked
import Definitions.hex_4e.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopBasisChange
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_bd.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleSub
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
import Definitions.hex_be.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopStacked
import Theorems.hex_9f.hex_93.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_self_7ba7234f7bca
import Theorems.hex_1d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_withStdMetric_eq_65bf1c4b3a07
import Theorems.hex_99.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_TopDualStacked_degForm_iff_84ff5f472576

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
namespace GroundTheory.Heights₂.Heights.TopDualStacked
theorem _root_.solution (hBasis : DualTopBasisChange.Statement) {F G : HermLattice K i}
    (h : G.lattice = F.lattice) : DegForm F G := by
  rw [degForm_iff, withStdMetric_eq h]
  exact degForm_self hBasis _
end GroundTheory.Heights₂.Heights.TopDualStacked
