-- Prove2me | solution 2 for GroundTheory.Automorphic.HarishChandra.rowDer_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:36.482858+00:00
-- url     : https://prove2.me/submissions/07c72640-13c6-42dc-b7ff-0ea56ccfd4ba

import Mathlib
import Definitions.hex_34.hex_bd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_RepBase
import Definitions.hex_02.hex_eb.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_FischerForm
import Definitions.hex_f0.hex_6f.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Fischer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
open MvPolynomial
variable {n : ℕ}
theorem solution (i j : Fin n) (f : Poly n) : rowDer i j f = rowOp i j f := by 
  rfl
