-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:53.907382+00:00
-- url     : https://prove2.me/submissions/f5f0fa64-dcd5-4f22-b709-18545df72977

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_e9.hex_ac.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_fn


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
theorem _root_.solution (g gb : MA.SmQ P.r P.TT) : MA.sc P (MA.DQ P) ((MA.DQ P).fnP g gb) ∈ locAlg P :=
  fun _ _ f hf ρ q hq => by rw [mulBy_fn, hf ρ q hq, mul_zero]
end Formalism.FourierDecayAlt.P.NormalFormRelations
