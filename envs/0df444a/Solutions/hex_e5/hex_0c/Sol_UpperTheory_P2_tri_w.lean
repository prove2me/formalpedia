-- Prove2me | solution 1 for UpperTheory.P2.tri_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:17.932803+00:00
-- url     : https://prove2.me/submissions/6519573c-4ed3-46c3-8427-15f66404f8a9

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Theorems.hex_91.hex_6c.Thm_UpperTheory_P2_spc_hom_ext
import Theorems.hex_4e.hex_aa.Thm_UpperTheory_P2_single_ext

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
namespace UpperTheory.P2
theorem _root_.solution (E : Spc) (N : ℕ) : (prod.fst : E ⨯ Dv N ⟶ E) ≫ triv E N = (prod.snd ≫ Dv.toPGL N) ≫ PGL.pr N := by
  refine spc_hom_ext fun p T x => ?_
  refine single_ext _ _ (fun i j f => ?_)
  rfl
end UpperTheory.P2
