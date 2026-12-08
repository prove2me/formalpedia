-- Prove2me | solution 3 for Formalism.L2.G.Pend.cc_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:53:45.440862+00:00
-- url     : https://prove2.me/submissions/7271fa4d-d787-4282-a2d1-a8202511e9f9

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
theorem solution (b : PowerSeries (K0 p)) :
    PowerSeries.constantCoeff (PowerSeries.map (k0ToC p) b) = k0ToC p (PowerSeries.constantCoeff b) := by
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
  | (try unfold PowerSeries.constantCoeff; try unfold PowerSeries.map; try unfold k0ToC; first | rfl | ring | abel | norm_num | simp_all | grind)
