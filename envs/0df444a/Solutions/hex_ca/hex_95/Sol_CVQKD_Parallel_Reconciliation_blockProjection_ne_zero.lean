-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.blockProjection_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:51.517703+00:00
-- url     : https://prove2.me/submissions/096793ff-41fa-40fd-bccf-76204ec91055

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Exact grouping of interleaved real and imaginary record coordinates into
consecutive real blocks of dimension eight. The grouping and blockwise maps
are real Hilbert isometries, so their Lebesgue and Gaussian transport uses no
spherical distribution or separate independent-block premise. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation

theorem solution (n : ℕ) (hn : 4 ∣ n) (b : Fin (n / 4)) :
    blockProjection n hn b ≠ 0 := by
  intro h
  have hh := LinearMap.congr_fun h
    ((blockCoordinates n hn).symm (PiLp.single 2 b defaultDirection))
  have hd : defaultDirection = 0 := by
    simpa only [blockProjection_apply, LinearIsometryEquiv.apply_symm_apply,
      PiLp.single_eq_same, LinearMap.zero_apply] using hh
  have he := congrArg norm hd
  simp at he
