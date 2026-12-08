-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.Geo.fsLp_smul_I
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:42.111971+00:00
-- url     : https://prove2.me/submissions/d4022875-2ccd-407f-9461-586ce1a0c910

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fsLp; try unfold Complex.I; first | rfl | ring | abel | norm_num | simp_all | grind)
