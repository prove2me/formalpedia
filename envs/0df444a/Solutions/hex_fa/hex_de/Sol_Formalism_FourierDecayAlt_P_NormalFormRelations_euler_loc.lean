-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.euler_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:42:20.47506+00:00
-- url     : https://prove2.me/submissions/63b1935d-cc7b-4781-91e7-5991068865be

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (v : M.Var P.r) {U : Set (MA.E P.r)} (hU : IsOpen U) (f : MA.SmQ P.r P.TT)
    (hf : ∀ q : MA.Qp P.r P.TT, q.1 ∈ U → MA.evQ P f q = 0) (q : MA.Qp P.r P.TT) (hq : q.1 ∈ U) :
    MA.evQ P (MA.eulerQ v f) q = 0 := by
  have h0 : MA.ext f.1 =ᶠ[nhds q.1] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hq] with x hx
    unfold MA.ext
    split_ifs with h
    · exact hf ⟨x, h⟩ hx
    · rfl
  show MA.coordE v q.1 * MA.wirt v (MA.ext f.1) q.1 = 0
  simp [MA.wirt, h0.fderiv_eq]
end Formalism.FourierDecayAlt.P.NormalFormRelations
