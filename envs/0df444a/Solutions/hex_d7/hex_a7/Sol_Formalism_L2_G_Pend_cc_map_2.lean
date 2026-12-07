-- Prove2me | solution 2 for Formalism.L2.G.Pend.cc_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:48.982467+00:00
-- url     : https://prove2.me/submissions/e68cedb2-e14e-4d5f-b6cb-666ab36d3537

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
