-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.fsLp_smul_I
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:26.297479+00:00
-- url     : https://prove2.me/submissions/355db908-2783-4f79-b958-1017448db38b

import Definitions.hex_9f.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsSemipositiveOn
import Definitions.hex_49.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_FsMetricFinIsSemipositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
variable {ι : Type*} [Fintype ι]
theorem solution (w : ι → ℂ) : fsLp ι (Complex.I • w) = Complex.I • fsLp ι w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
