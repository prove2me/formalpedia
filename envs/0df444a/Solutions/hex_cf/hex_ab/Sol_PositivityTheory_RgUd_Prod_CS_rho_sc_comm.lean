-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.CS.rho_sc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:42:36.844135+00:00
-- url     : https://prove2.me/submissions/f825d154-a03b-4828-b30a-793d3a22e153

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_90.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralGenerators_CentralSubGen
import Theorems.hex_0e.hex_d5.Thm_PositivityTheory_RgUd_Prod_CS_sc_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.CS
variable {k : Type} [Field k]
namespace PositivityTheory.RgUd.Prod.CS
theorem _root_.solution {n : ℕ} (A : GRep k n) (y : kˣ) (g : GL (Fin n) k) (v : A.V) :
    A.ρ (sc n y) (A.ρ g v) = A.ρ g (A.ρ (sc n y) v) := by
  rw [← Module.End.mul_apply, ← map_mul, sc_comm, map_mul, Module.End.mul_apply]
end PositivityTheory.RgUd.Prod.CS
