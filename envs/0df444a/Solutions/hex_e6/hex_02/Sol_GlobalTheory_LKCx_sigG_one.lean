-- Prove2me | solution 1 for GlobalTheory.LKCx.sigG_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:24.244699+00:00
-- url     : https://prove2.me/submissions/bbef86b3-0a34-47dd-8844-84525c9653fa

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Theorems.hex_1b.hex_3b.Thm_GlobalTheory_LKRes_frobQ_degree_one
import Theorems.hex_3c.hex_d8.Thm_GlobalTheory_LKRes_sigRes_degree_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKCx
theorem _root_.solution (G : HTGroup p) (g : Gr G 1) : sigG G 1 g = g := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · show GlobalTheory.LKLoc.sig p (Q0 p) 1 1 g.1 = g.1
    refine Units.ext (Matrix.ext fun i j => ?_)
    exact DFunLike.congr_fun (frobQ_degree_one p) ((g.1 : Matrix (Fin 1) (Fin 1) (Qr p 1)) i j)
  · show sigRes p (G.Fw i) G.n 1 (g.2 i) = g.2 i
    rw [sigRes_degree_one]; rfl
end GlobalTheory.LKCx
