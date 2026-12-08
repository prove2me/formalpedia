-- Prove2me | solution 3 for UpperTheory.P2.tri_w
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:40.330564+00:00
-- url     : https://prove2.me/submissions/e73429af-24c7-432c-9514-d97a7136a83a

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
variable {N p : ℕ} {T : Scheme.{0}}
theorem solution (E : Spc) (N : ℕ) : (prod.fst : E ⨯ Dv N ⟶ E) ≫ triv E N = (prod.snd ≫ Dv.toPGL N) ≫ PGL.pr N := by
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
  | (try unfold triv; try unfold prod.snd; try unfold Dv.toPGL; first | rfl | omega | ring | norm_num | simp_all | grind)
