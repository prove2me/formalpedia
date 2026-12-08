-- Prove2me | solution 3 for UpperTheory.P2.vx_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:14.855769+00:00
-- url     : https://prove2.me/submissions/116811b9-4139-4a71-8d17-b534f2ee6862

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}
theorem solution {N : ℕ} (g : V ⟶ T) (x : Sx (Dv N) p T) (k) :
    vx (x.res g) k = (Um.map N g.appTop.hom).obj (vx x k) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold x.res; try unfold Um.map; try unfold g.appTop.hom; first | rfl | omega | ring | norm_num | simp_all | grind)
